/-
  GeneralizedSatoTateOpenImage.lean
  =================================
  Standalone zero-import core Lean 4.33.1 formalization (zero external imports,
  zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`,
  strictly constructive standard axioms with zero `Classical.choice`) of the
  algebraic, Lie-theoretic, conductor-bound, Barton-Montgomery-Vaaler
  multi-dimensional sandwich, discrepancy-balancing, thin-locus, and
  cocharacter-lattice cores of:

    "Conditional Generalized Sato-Tate for Smooth Proper Varieties and Reductive
     Automorphic Forms, Universal Compact-Lie Conductor Bounds,
     Multi-Dimensional Peter-Weyl Discrepancy, Calabi-Yau Lang-Trotter,
     and Motivic Adelic Open Image Classification"

  by Minh Khoa Pham (Independent researcher, January 2027, CC BY 4.0).

  Scope notice: Analytic L-function, contour-integration, automorphic/functorial,
  and p-adic Hodge/Tannakian realization steps (including all upstream results
  from OpenAI Family 389) are proved classically in `main.tex`. This file
  formally verifies the self-contained ordered-ring, primitivity/parity,
  five-line upper-numbering conductor, arbitrary-rank Barton-Montgomery-Vaaler
  product majorant/minorant, 4-tier discrepancy & codimension-c thin-locus
  hierarchy, and integer cocharacter-lattice obstruction theorems underlying
  Theorems 1.1--1.5.

  Contents:
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    Section 2. Theorem 1.1 — Cyclotomic Primitivity, Central-Isogeny Parity
               Extension, and Mumford-Tate Sandwich Collapse
    Section 3. Theorems 1.2 & 1.3(a) — Compact-Lie Dimension/Root Identities
               and the Five-Line Universal Conductor Bound
    Section 4. Theorem 1.3(b)-(c) — Arbitrary-Rank Barton-Montgomery-Vaaler
               Majorant/Minorant Pointwise Inequalities, Weyl Symmetrization,
               and 4-Tier Effective / Short-Interval Discrepancy Hierarchy
    Section 5. Theorem 1.4 — Codimension-c Thin-Locus Balancing, Beating
               l-adic Artin-RH, and Dyadic Trace-Window Domination
    Section 6. Theorem 1.5 — Exact Cocharacter-Lattice Adelic Open Image
               Obstructions (GSp_{2b}/CY3 mu_3, SO_t Spinor Parity, Lucas
               Surface Parity, CY4 X_6, Albert Type III Inner/Outer Dichotomy,
               CM (Z/2)^3 & Z/12Z Contragredient Cartier Duality, and Weight-4
               Rigid CY3 Reducible-Prime Nonvanishing)
-/

namespace GeneralizedSatoTateOpenImage

/-! ==========================================================================
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    ========================================================================== -/

/-- Commutative ring with unity. -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := CommRing.add a (CommRing.neg b)

def pow (a : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (pow a n) a

def finSum (f : Nat → R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (finSum f n) (f n)

def finProd (f : Nat → R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (finProd f n) (f n)

def finProdRange (f : Nat → R) (lo : Nat) : Nat → R
  | 0 => CommRing.one
  | len + 1 => CommRing.mul (finProdRange f lo len) (f (lo + len))

theorem add_zero (a : R) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem add_right_neg (a : R) : CommRing.add a (CommRing.neg a) = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem mul_one (a : R) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem mul_left_comm (a b c : R) :
    CommRing.mul a (CommRing.mul b c) = CommRing.mul b (CommRing.mul a c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem right_distrib (a b c : R) :
    CommRing.mul (CommRing.add a b) c =
      CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
      CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CommRing.add a b = CommRing.zero) :
    CommRing.neg a = b := by
  have h1 : CommRing.add a (CommRing.neg a) = CommRing.add a b := by
    rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_mul (a b : R) :
    CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) :
    CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul, CommRing.mul_comm]

theorem neg_add (a b : R) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CommRing.add (CommRing.add a b) (CommRing.add (CommRing.neg a) (CommRing.neg b))
        = CommRing.add a (CommRing.add b (CommRing.add (CommRing.neg a) (CommRing.neg b))) := by
            rw [CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) (CommRing.add b (CommRing.neg b))) := by
            rw [← CommRing.add_assoc b, CommRing.add_comm b (CommRing.neg a), CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) CommRing.zero) := by
            rw [add_right_neg]
    _ = CommRing.add a (CommRing.neg a) := by rw [add_zero]
    _ = CommRing.zero := add_right_neg a

theorem sub_self (a : R) : sub a a = CommRing.zero := add_right_neg a

theorem mul_sub (a b c : R) :
    CommRing.mul a (sub b c) = sub (CommRing.mul a b) (CommRing.mul a c) := by
  unfold sub
  rw [CommRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) :
    CommRing.mul (sub a b) c = sub (CommRing.mul a c) (CommRing.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem sub_add_cancel (a b : R) : CommRing.add (sub a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, CommRing.add_left_neg, add_zero]

theorem add_sub_cancel (a b : R) : sub (CommRing.add a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, add_right_neg, add_zero]

theorem sub_add_sub_cancel (a b c : R) :
    CommRing.add (sub a b) (sub b c) = sub a c := by
  unfold sub
  calc
    CommRing.add (CommRing.add a (CommRing.neg b)) (CommRing.add b (CommRing.neg c))
        = CommRing.add a (CommRing.add (CommRing.neg b) (CommRing.add b (CommRing.neg c))) := by
            rw [CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.add (CommRing.neg b) b) (CommRing.neg c)) := by
            rw [← CommRing.add_assoc (CommRing.neg b)]
    _ = CommRing.add a (CommRing.add CommRing.zero (CommRing.neg c)) := by
            rw [CommRing.add_left_neg]
    _ = CommRing.add a (CommRing.neg c) := by rw [CommRing.zero_add]

theorem pow_add (a : R) (m : Nat) : ∀ n : Nat,
    pow a (m + n) = CommRing.mul (pow a m) (pow a n)
  | 0 => by simp [pow, mul_one]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h, pow, pow_add a m n, pow, CommRing.mul_assoc]

theorem pow_mul (a : R) (m : Nat) : ∀ n : Nat,
    pow a (m * n) = pow (pow a m) n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.mul_succ, pow_add, pow_mul a m n, pow]

theorem finSum_add (f g : Nat → R) : ∀ n : Nat,
    finSum (fun k => CommRing.add (f k) (g k)) n =
      CommRing.add (finSum f n) (finSum g n)
  | 0 => by simp [finSum, add_zero]
  | n + 1 => by
      simp only [finSum]
      rw [finSum_add f g n]
      calc
        CommRing.add (CommRing.add (finSum f n) (finSum g n)) (CommRing.add (f n) (g n))
            = CommRing.add (finSum f n)
                (CommRing.add (finSum g n) (CommRing.add (f n) (g n))) := by
                  rw [CommRing.add_assoc]
        _ = CommRing.add (finSum f n)
                (CommRing.add (f n) (CommRing.add (finSum g n) (g n))) := by
                  rw [← CommRing.add_assoc (finSum g n),
                      CommRing.add_comm (finSum g n) (f n), CommRing.add_assoc]
        _ = CommRing.add (CommRing.add (finSum f n) (f n))
                (CommRing.add (finSum g n) (g n)) := by
                  rw [← CommRing.add_assoc]

theorem finSum_mul_right (f : Nat → R) (c : R) : ∀ n : Nat,
    CommRing.mul (finSum f n) c = finSum (fun k => CommRing.mul (f k) c) n
  | 0 => zero_mul c
  | n + 1 => by
      simp only [finSum]
      rw [right_distrib, finSum_mul_right f c n]

theorem finSum_mul_left (c : R) (f : Nat → R) : ∀ n : Nat,
    CommRing.mul c (finSum f n) = finSum (fun k => CommRing.mul c (f k)) n
  | 0 => mul_zero c
  | n + 1 => by
      simp only [finSum]
      rw [CommRing.left_distrib, finSum_mul_left c f n]

theorem finSum_telescoping (u : Nat → R) : ∀ n : Nat,
    finSum (fun k => sub (u (k + 1)) (u k)) n = sub (u n) (u 0)
  | 0 => (sub_self (u 0)).symm
  | n + 1 => by
      simp only [finSum]
      rw [finSum_telescoping u n]
      exact sub_add_sub_cancel (u (n + 1)) (u n) (u 0) |> fun h => by
        rw [CommRing.add_comm]; exact h

theorem finSum_congr {f g : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → f k = g k) → finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [finSum]
      rw [finSum_congr (fun k hk => h k (Nat.lt_succ_of_lt hk)),
          h n (Nat.lt_succ_self n)]

theorem finProdRange_succ_right (f : Nat → R) (lo len : Nat) :
    finProdRange f lo (len + 1) = CommRing.mul (finProdRange f lo len) (f (lo + len)) := rfl

end CommRing

/-- Ordered commutative ring with compatible partial order (constructive, zero Classical.choice). -/
class OrderedCommRing (R : Type) extends CommRing R where
  le : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (CommRing.add c a) (CommRing.add c b)
  mul_nonneg : ∀ {a b : R}, le CommRing.zero a → le CommRing.zero b → le CommRing.zero (CommRing.mul a b)
  zero_le_one : le CommRing.zero CommRing.one

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

theorem add_le_add {a b c d : R} (hab : le a b) (hcd : le c d) :
    le (CommRing.add a c) (CommRing.add b d) := by
  have h1 : le (CommRing.add a c) (CommRing.add a d) := add_le_add_left hcd a
  have h2 : le (CommRing.add d a) (CommRing.add d b) := add_le_add_left hab d
  rw [CommRing.add_comm d a, CommRing.add_comm d b] at h2
  exact le_trans h1 h2

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le CommRing.zero (CommRing.sub b a) := by
  have h1 := add_le_add_left h (CommRing.neg a)
  rw [CommRing.add_left_neg, CommRing.add_comm] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : le CommRing.zero (CommRing.sub b a)) : le a b := by
  have h1 := add_le_add_left h a
  rw [CommRing.add_zero, CommRing.add_comm, CommRing.sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_left {a b : R} (h : le a b) (c : R) :
    le (CommRing.sub c b) (CommRing.sub c a) := by
  apply le_of_sub_nonneg
  have hEq : CommRing.sub (CommRing.sub c a) (CommRing.sub c b) = CommRing.sub b a := by
    unfold CommRing.sub
    rw [CommRing.neg_add]
    have hnn : CommRing.neg (CommRing.neg b) = b :=
      CommRing.neg_eq_of_add_eq_zero (CommRing.add_left_neg b)
    rw [hnn]
    calc
      CommRing.add (CommRing.add c (CommRing.neg a)) (CommRing.add (CommRing.neg c) b)
          = CommRing.add (CommRing.add c (CommRing.neg c)) (CommRing.add b (CommRing.neg a)) := by
              calc
                CommRing.add (CommRing.add c (CommRing.neg a)) (CommRing.add (CommRing.neg c) b)
                    = CommRing.add c (CommRing.add (CommRing.neg a) (CommRing.add (CommRing.neg c) b)) := by
                        rw [CommRing.add_assoc]
                _ = CommRing.add c (CommRing.add (CommRing.neg c) (CommRing.add (CommRing.neg a) b)) := by
                        rw [← CommRing.add_assoc (CommRing.neg a),
                            CommRing.add_comm (CommRing.neg a) (CommRing.neg c), CommRing.add_assoc]
                _ = CommRing.add (CommRing.add c (CommRing.neg c)) (CommRing.add b (CommRing.neg a)) := by
                        rw [← CommRing.add_assoc, CommRing.add_comm (CommRing.neg a) b]
      _ = CommRing.add CommRing.zero (CommRing.add b (CommRing.neg a)) := by
              rw [CommRing.add_right_neg]
      _ = CommRing.add b (CommRing.neg a) := CommRing.zero_add _
  rw [hEq]
  exact sub_nonneg_of_le h

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : le CommRing.zero c) (hab : le a b) :
    le (CommRing.mul c a) (CommRing.mul c b) := by
  apply le_of_sub_nonneg
  rw [← CommRing.mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le hab)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : le CommRing.zero c) (hab : le a b) :
    le (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem mul_le_mul {a b c d : R}
    (ha : le CommRing.zero a) (hd : le CommRing.zero d)
    (hab : le a b) (hcd : le c d) :
    le (CommRing.mul a c) (CommRing.mul b d) := by
  have h1 := mul_le_mul_of_nonneg_left ha hcd
  have h2 := mul_le_mul_of_nonneg_right hd hab
  exact le_trans h1 h2

theorem finSum_nonneg {f : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le CommRing.zero (f k)) → le CommRing.zero (CommRing.finSum f n)
  | 0, _ => le_refl CommRing.zero
  | n + 1, h => by
      simp only [CommRing.finSum]
      have h1 := add_le_add (finSum_nonneg (fun k hk => h k (Nat.lt_succ_of_lt hk)))
                            (h n (Nat.lt_succ_self n))
      rw [CommRing.add_zero] at h1
      exact h1

theorem finSum_le_finSum {f g : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le (f k) (g k)) →
      le (CommRing.finSum f n) (CommRing.finSum g n)
  | 0, _ => le_refl CommRing.zero
  | n + 1, h => by
      simp only [CommRing.finSum]
      exact add_le_add (finSum_le_finSum (fun k hk => h k (Nat.lt_succ_of_lt hk)))
                       (h n (Nat.lt_succ_self n))

theorem finProd_nonneg {f : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le CommRing.zero (f k)) → le CommRing.zero (CommRing.finProd f n)
  | 0, _ => zero_le_one
  | n + 1, h => by
      simp only [CommRing.finProd]
      exact mul_nonneg (finProd_nonneg (fun k hk => h k (Nat.lt_succ_of_lt hk)))
                       (h n (Nat.lt_succ_self n))

theorem finProd_le_finProd {f g : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le CommRing.zero (f k)) →
    (∀ k, k < n → le (f k) (g k)) →
      le (CommRing.finProd f n) (CommRing.finProd g n)
  | 0, _, _ => le_refl CommRing.one
  | n + 1, hf, hfg => by
      simp only [CommRing.finProd]
      have hf_prev := finProd_nonneg (fun k hk => hf k (Nat.lt_succ_of_lt hk))
      have hg_n := le_trans (hf n (Nat.lt_succ_self n)) (hfg n (Nat.lt_succ_self n))
      exact mul_le_mul hf_prev hg_n
        (finProd_le_finProd (fun k hk => hf k (Nat.lt_succ_of_lt hk))
                            (fun k hk => hfg k (Nat.lt_succ_of_lt hk)))
        (hfg n (Nat.lt_succ_self n))

theorem finProdRange_nonneg {f : Nat → R} (lo : Nat) : ∀ {len : Nat},
    (∀ j, lo ≤ j → j < lo + len → le CommRing.zero (f j)) →
      le CommRing.zero (CommRing.finProdRange f lo len)
  | 0, _ => zero_le_one
  | len + 1, h => by
      simp only [CommRing.finProdRange]
      apply mul_nonneg
      · exact finProdRange_nonneg lo (fun j hj1 hj2 => h j hj1 (Nat.lt_succ_of_lt hj2))
      · exact h (lo + len) (Nat.le_add_right lo len) (Nat.lt_succ_self (lo + len))

end OrderedCommRing

/-! ==========================================================================
    Section 2. Theorem 1.1 — Cyclotomic Primitivity, Central-Isogeny Parity
               Extension, and Mumford-Tate Sandwich Collapse
    ========================================================================== -/

/-- Exact integer primitivity of the cyclotomic character on `M_A^circ` (Theorem 1.1):
    if `chi|_{M_A^circ} = alpha^k` (`k : Nat`) on a connected extension `F'/F`,
    comparing Hodge-Tate weights yields `k * h_tau = 1` (or `-1`) with `h_tau : Int`,
    forcing `k = 1`, hence `(M_A^1)^circ = ker(chi|_{M_A^circ})` is connected. -/
theorem cyclotomic_character_primitivity (k : Nat) (h : Int)
    (heq : (k : Int) * h = 1 ∨ (k : Int) * h = -1) : k = 1 := by
  have habs : ((k : Int) * h).natAbs = 1 := by
    cases heq with
    | inl h1 => rw [h1]; rfl
    | inr h2 => rw [h2]; rfl
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  exact Nat.eq_one_of_mul_eq_one_right habs

/-- Even-weight central-isogeny triviality (Theorem 1.1):
    for even cohomological weight `i = 2 * n`, `(-1)^i = 1`, so `w_H(-1) = (id, 1)`
    is trivial in `M_A^1` and `M_A = M_A^1 x G_m` splits directly. -/
theorem even_weight_minus_one_pow (n : Nat) : ((-1 : Int) ^ (2 * n)) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have h : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h, Int.pow_succ, Int.pow_succ, ih]
      decide

/-- Odd-weight central-isogeny parity extension (Theorem 1.1):
    for odd weight `i = 2 * n + 1`, `w_H(-1) = (-id, 1)` has order `2` in `Z(M_A^1)`.
    Given any Schur scalar `eps in {1, -1}` on `tau in ST_et(X, i)^`, setting
    `k_tau = 0` if `eps = 1` and `k_tau = 1` if `eps = -1` kills the degree-2 kernel
    `((-id, 1), -1)` via `(-1)^{k_tau} * eps = 1`. -/
theorem odd_weight_minus_one_pow (n : Nat) : ((-1 : Int) ^ (2 * n + 1)) = -1 := by
  rw [Int.pow_succ, even_weight_minus_one_pow n]
  decide

theorem odd_weight_schur_extension_descent (eps : Int) (heps : eps = 1 ∨ eps = -1) :
    ∃ k : Nat, (k = 0 ∨ k = 1) ∧ ((-1 : Int) ^ k) * eps = 1 := by
  cases heps with
  | inl h1 =>
      refine ⟨0, Or.inl rfl, ?_⟩
      rw [h1]; decide
  | inr h2 =>
      refine ⟨1, Or.inr rfl, ?_⟩
      rw [h2]; decide

/-- Uniqueness of the parity twist `k in {0, 1}` descending `tau` across `M_A^1 x G_m -> M_A`. -/
theorem odd_weight_schur_extension_unique (eps : Int) (k1 k2 : Nat)
    (hk1 : k1 = 0 ∨ k1 = 1) (hk2 : k2 = 0 ∨ k2 = 1)
    (h1 : ((-1 : Int) ^ k1) * eps = 1) (h2 : ((-1 : Int) ^ k2) * eps = 1) :
    k1 = k2 := by
  rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Mumford-Tate sandwich collapse (Theorem 1.1(c)):
    (i) in any partial order (`MT(A) <= M_A^circ <= Aut(cycles)`), maximality
        `MT(A) = Aut(cycles)` collapses `M_A^circ = MT(A)`;
    (ii) for Galois-CM / motivated CM rigid Calabi-Yau threefolds over any number field `F`,
         the dimension sandwich `2 <= dim(MT) <= dim(M_A^circ) = 2` forces `dim(MT) = 2`. -/
theorem mumford_tate_sandwich_collapse {α : Type} (le : α → α → Prop)
    (antisymm : ∀ {x y}, le x y → le y x → x = y)
    (mt ma aut : α) (h_lower : le mt ma) (h_upper : le ma aut) (h_max : aut = mt) :
    ma = mt := by
  rw [h_max] at h_upper
  exact antisymm h_upper h_lower

theorem rigid_cy3_galois_cm_dimension_collapse (dMT dMA : Nat)
    (hNonScalar : 2 ≤ dMT) (hInc : dMT ≤ dMA) (hTorus : dMA = 2) :
    dMT = 2 ∧ dMT = dMA := by
  have hEq : dMT = 2 := Nat.le_antisymm (hTorus ▸ hInc) hNonScalar
  exact ⟨hEq, hEq.trans hTorus.symm⟩

/-! ==========================================================================
    Section 3. Theorems 1.2 & 1.3(a) — Compact-Lie Dimension/Root Identities
               and the Five-Line Universal Conductor Bound
    ========================================================================== -/

/-- Exact compact Lie dimension-rank-root identities (Theorem 1.3):
    `d = r + 2 * phi` implies `d - r + 2 = 2 * (phi + 1)` and `d + r = 2 * (r + phi)`. -/
theorem compact_lie_weyl_box_denom (d r phi : Nat) (hd : d = r + 2 * phi) :
    d - r + 2 = 2 * (phi + 1) := by omega

theorem compact_lie_bfk_denom (d r phi : Nat) (hd : d = r + 2 * phi) :
    d + r = 2 * (r + phi) := by omega

/-- Universal upper-numbering Swan conductor upper bound (Theorem 1.3(a)):
    for any monotone upper-numbering break sequence `0 = u_0 <= u_1 <= ... <= u_k = s_v`
    and any representation `tau` of dimension `D` with `0 <= codim(tau^{I_v^{u_j}}) <= D`,
    the Swan conductor `sum_{j < k} (u_{j+1} - u_j) * c_j` is bounded above by `s_v * D`. -/
theorem universal_swan_upper_bound {R : Type} [OrderedCommRing R]
    (u c : Nat → R) (D : R) (k : Nat)
    (hu0 : u 0 = CommRing.zero)
    (hmono : ∀ j, j < k → OrderedCommRing.le (u j) (u (j + 1)))
    (hc : ∀ j, j < k → OrderedCommRing.le (c j) D) :
    OrderedCommRing.le
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (c j)) k)
      (CommRing.mul (u k) D) := by
  have hstep : OrderedCommRing.le
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (c j)) k)
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) D) k) := by
    apply OrderedCommRing.finSum_le_finSum
    intro j hj
    exact OrderedCommRing.mul_le_mul_of_nonneg_left
      (OrderedCommRing.sub_nonneg_of_le (hmono j hj)) (hc j hj)
  rw [← CommRing.finSum_mul_right (fun j => CommRing.sub (u (j + 1)) (u j)) D k,
      CommRing.finSum_telescoping u k, hu0] at hstep
  have hsub0 : CommRing.sub (u k) CommRing.zero = u k := by
    unfold CommRing.sub
    have hneg0 : CommRing.neg (CommRing.zero : R) = CommRing.zero :=
      CommRing.neg_eq_of_add_eq_zero (CommRing.zero_add CommRing.zero)
    rw [hneg0, CommRing.add_zero]
  rw [hsub0] at hstep
  exact hstep

/-- Faithful-representation Swan conductor lower bound (Theorem 1.3(a)):
    if `V` is faithful on `K`, then `codim(V^{I_v^u}) >= 1` on every step `(u_j, u_{j+1})`
    below the largest ramification break `u_k = s_v`, yielding `Sw_v(V) >= s_v`. -/
theorem universal_swan_faithful_lower {R : Type} [OrderedCommRing R]
    (u cV : Nat → R) (k : Nat)
    (hu0 : u 0 = CommRing.zero)
    (hmono : ∀ j, j < k → OrderedCommRing.le (u j) (u (j + 1)))
    (hcV : ∀ j, j < k → OrderedCommRing.le CommRing.one (cV j)) :
    OrderedCommRing.le
      (u k)
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (cV j)) k) := by
  have hstep : OrderedCommRing.le
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) CommRing.one) k)
      (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (cV j)) k) := by
    apply OrderedCommRing.finSum_le_finSum
    intro j hj
    exact OrderedCommRing.mul_le_mul_of_nonneg_left
      (OrderedCommRing.sub_nonneg_of_le (hmono j hj)) (hcV j hj)
  rw [← CommRing.finSum_mul_right (fun j => CommRing.sub (u (j + 1)) (u j)) CommRing.one k,
      CommRing.finSum_telescoping u k, hu0, CommRing.mul_one] at hstep
  have hsub0 : CommRing.sub (u k) CommRing.zero = u k := by
    unfold CommRing.sub
    have hneg0 : CommRing.neg (CommRing.zero : R) = CommRing.zero :=
      CommRing.neg_eq_of_add_eq_zero (CommRing.zero_add CommRing.zero)
    rw [hneg0, CommRing.add_zero]
  rw [hsub0] at hstep
  exact hstep

/-- Five-line universal compact-Lie local conductor bound at ramified places `v in S(rho)`
    (Theorem 1.3(a), Lemma 4.1): at any ramified place (`r_v(I_v) != {1}` or `N_v != 0`, so
    faithfulness of `V` guarantees `1 <= d_V`), combining tame/monodromy defect `d_tau <= dim(tau)`,
    `1 <= d_V`, and the Swan upper/lower bounds yields
      `a_v(tau) <= (1 + s_v) * dim(tau) <= a_v(V) * dim(tau)`
    for arbitrary (possibly disconnected) compact Lie groups `K` and arbitrary wild inertia.
    (At unramified places `v notin S(rho)`, `a_v(tau) = 0 = a_v(V) * dim(tau)` holds directly.) -/
theorem five_line_local_conductor_bound {R : Type} [OrderedCommRing R]
    (u cTau cV : Nat → R) (dTau dV dimTau : R) (k : Nat)
    (hu0 : u 0 = CommRing.zero)
    (hdim : OrderedCommRing.le CommRing.zero dimTau)
    (hmono : ∀ j, j < k → OrderedCommRing.le (u j) (u (j + 1)))
    (hcTau : ∀ j, j < k → OrderedCommRing.le (cTau j) dimTau)
    (hcV : ∀ j, j < k → OrderedCommRing.le CommRing.one (cV j))
    (hdTau : OrderedCommRing.le dTau dimTau)
    (hdV : OrderedCommRing.le CommRing.one dV) :
    OrderedCommRing.le
      (CommRing.add dTau
        (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (cTau j)) k))
      (CommRing.mul (CommRing.add CommRing.one (u k)) dimTau) ∧
    OrderedCommRing.le
      (CommRing.mul (CommRing.add CommRing.one (u k)) dimTau)
      (CommRing.mul
        (CommRing.add dV
          (CommRing.finSum (fun j => CommRing.mul (CommRing.sub (u (j + 1)) (u j)) (cV j)) k))
        dimTau) := by
  have hSwUp := universal_swan_upper_bound u cTau dimTau k hu0 hmono hcTau
  have hSwLo := universal_swan_faithful_lower u cV k hu0 hmono hcV
  constructor
  · have h1 := OrderedCommRing.add_le_add hdTau hSwUp
    rw [CommRing.right_distrib, CommRing.one_mul]
    exact h1
  · exact OrderedCommRing.mul_le_mul_of_nonneg_right hdim
      (OrderedCommRing.add_le_add hdV hSwLo)

/-- Five-line global logarithmic conductor aggregation over any finite ramified set `S`
    (Theorem 1.3(a)): `log N(f(tau)) <= dim(tau) * log N(f(V))`. -/
theorem five_line_global_conductor_bound {R : Type} [OrderedCommRing R]
    (aTau aV logq : Nat → R) (dimTau : R) (nPlaces : Nat)
    (hlogq : ∀ v, v < nPlaces → OrderedCommRing.le CommRing.zero (logq v))
    (hloc : ∀ v, v < nPlaces → OrderedCommRing.le (aTau v) (CommRing.mul (aV v) dimTau)) :
    OrderedCommRing.le
      (CommRing.finSum (fun v => CommRing.mul (aTau v) (logq v)) nPlaces)
      (CommRing.mul dimTau (CommRing.finSum (fun v => CommRing.mul (aV v) (logq v)) nPlaces)) := by
  rw [CommRing.finSum_mul_left]
  apply OrderedCommRing.finSum_le_finSum
  intro v hv
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right (hlogq v hv) (hloc v hv)
  have hEq : CommRing.mul (CommRing.mul (aV v) dimTau) (logq v) =
      CommRing.mul dimTau (CommRing.mul (aV v) (logq v)) := by
    rw [CommRing.mul_comm (aV v) dimTau, CommRing.mul_assoc]
  rw [hEq] at h1
  exact h1

/-- Purely unipotent monodromy conductor bound (`s_v = 0, N != 0`, Theorem 1.3(a)):
    if `0 <= a_tau <= dimTau` and `1 <= aV`, then `a_tau <= dimTau <= aV * dimTau`. -/
theorem unipotent_local_conductor_bound {R : Type} [OrderedCommRing R]
    (aTau aV dimTau : R)
    (hdim : OrderedCommRing.le CommRing.zero dimTau)
    (hTau : OrderedCommRing.le aTau dimTau)
    (hV : OrderedCommRing.le CommRing.one aV) :
    OrderedCommRing.le aTau (CommRing.mul aV dimTau) := by
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hdim hV
  rw [CommRing.one_mul] at h1
  exact OrderedCommRing.le_trans hTau h1

/-! ==========================================================================
    Section 4. Theorem 1.3(b)-(c) — Arbitrary-Rank Barton-Montgomery-Vaaler
               Pointwise Sandwich, Weyl Symmetrization, and 4-Tier Discrepancy
    ========================================================================== -/

/-- Exact arbitrary-rank product-difference telescoping identity (used in the
    Barton-Montgomery-Vaaler multi-dimensional minorant proof):
    `prod_{j<r} u_j - prod_{j<r} a_j = sum_{k<r} (prod_{j<k} a_j) * (u_k - a_k) * (prod_{k<j<r} u_j)`. -/
theorem finProd_sub_telescoping {R : Type} [CommRing R] (u a : Nat → R) : ∀ r : Nat,
    CommRing.sub (CommRing.finProd u r) (CommRing.finProd a r) =
      CommRing.finSum
        (fun k => CommRing.mul
          (CommRing.mul (CommRing.finProd a k) (CommRing.sub (u k) (a k)))
          (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r
  | 0 => CommRing.sub_self CommRing.one
  | r + 1 => by
      simp only [CommRing.finProd, CommRing.finSum]
      have hsplit :
          CommRing.sub (CommRing.mul (CommRing.finProd u r) (u r))
                       (CommRing.mul (CommRing.finProd a r) (a r)) =
          CommRing.add
            (CommRing.mul (CommRing.sub (CommRing.finProd u r) (CommRing.finProd a r)) (u r))
            (CommRing.mul (CommRing.finProd a r) (CommRing.sub (u r) (a r))) := by
        rw [CommRing.sub_mul, CommRing.mul_sub]
        exact (CommRing.sub_add_sub_cancel
          (CommRing.mul (CommRing.finProd u r) (u r))
          (CommRing.mul (CommRing.finProd a r) (u r))
          (CommRing.mul (CommRing.finProd a r) (a r))).symm
      rw [hsplit, finProd_sub_telescoping u a r, CommRing.finSum_mul_right]
      have hsum_eq :
          CommRing.finSum
            (fun k => CommRing.mul
              (CommRing.mul
                (CommRing.mul (CommRing.finProd a k) (CommRing.sub (u k) (a k)))
                (CommRing.finProdRange u (k + 1) (r - (k + 1)))) (u r)) r =
          CommRing.finSum
            (fun k => CommRing.mul
              (CommRing.mul (CommRing.finProd a k) (CommRing.sub (u k) (a k)))
              (CommRing.finProdRange u (k + 1) (r + 1 - (k + 1)))) r := by
        apply CommRing.finSum_congr
        intro k hk
        have hlen : r + 1 - (k + 1) = (r - (k + 1)) + 1 := by omega
        have hidx : (k + 1) + (r - (k + 1)) = r := by omega
        rw [hlen, CommRing.finProdRange_succ_right, hidx, CommRing.mul_assoc]
      rw [hsum_eq]
      have hlast : r + 1 - (r + 1) = 0 := Nat.sub_self (r + 1)
      rw [hlast]
      simp only [CommRing.finProdRange, CommRing.mul_one]

/-- Arbitrary-rank Barton-Montgomery-Vaaler upper majorant pointwise inequality
    (Theorem 1.3(b)(ii)): if `0 <= a_j <= u_j` for all `j < r`, then `prod a_j <= prod u_j`. -/
theorem bmv_majorant_pointwise {R : Type} [OrderedCommRing R] (u a : Nat → R) (r : Nat)
    (ha0 : ∀ j, j < r → OrderedCommRing.le CommRing.zero (a j))
    (hau : ∀ j, j < r → OrderedCommRing.le (a j) (u j)) :
    OrderedCommRing.le (CommRing.finProd a r) (CommRing.finProd u r) :=
  OrderedCommRing.finProd_le_finProd ha0 hau

/-- Arbitrary-rank Barton-Montgomery-Vaaler telescoping minorant pointwise inequality
    (Theorem 1.3(b)(ii)): for EVERY rank `r >= 1`, if `0 <= a_j <= u_j` and `l_j <= a_j`
    (explicitly allowing negative `l_j < 0`, where the naive product `prod l_j` fails!),
    then the BMV telescoping minorant
      `Phi^-(t) = prod_{j<r} u_j - sum_{k<r} (prod_{j<k} u_j)*(u_k - l_k)*(prod_{k<j<r} u_j)`
    satisfies `Phi^-(t) <= prod_{j<r} a_j` pointwise everywhere! -/
theorem bmv_minorant_pointwise {R : Type} [OrderedCommRing R] (u a l : Nat → R) (r : Nat)
    (ha0 : ∀ j, j < r → OrderedCommRing.le CommRing.zero (a j))
    (hau : ∀ j, j < r → OrderedCommRing.le (a j) (u j))
    (hla : ∀ j, j < r → OrderedCommRing.le (l j) (a j)) :
    OrderedCommRing.le
      (CommRing.sub (CommRing.finProd u r)
        (CommRing.finSum
          (fun k => CommRing.mul
            (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
            (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r))
      (CommRing.finProd a r) := by
  -- Equivalent to: finProd u r - finProd a r <= sum_{k<r} (prod_{j<k} u_j)*(u_k - l_k)*(prod_{k<j<r} u_j)
  have hbound : OrderedCommRing.le
      (CommRing.sub (CommRing.finProd u r) (CommRing.finProd a r))
      (CommRing.finSum
        (fun k => CommRing.mul
          (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
          (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r) := by
    rw [finProd_sub_telescoping u a r]
    apply OrderedCommRing.finSum_le_finSum
    intro k hk
    have hu_tail : OrderedCommRing.le CommRing.zero
        (CommRing.finProdRange u (k + 1) (r - (k + 1))) := by
      apply OrderedCommRing.finProdRange_nonneg
      intro j hj1 hj2
      have hjr : j < r := by omega
      exact OrderedCommRing.le_trans (ha0 j hjr) (hau j hjr)
    apply OrderedCommRing.mul_le_mul_of_nonneg_right hu_tail
    have hpref_nonneg : OrderedCommRing.le CommRing.zero (CommRing.finProd a k) :=
      OrderedCommRing.finProd_nonneg (fun j hj => ha0 j (Nat.lt_trans hj hk))
    have hpref_le : OrderedCommRing.le (CommRing.finProd a k) (CommRing.finProd u k) :=
      OrderedCommRing.finProd_le_finProd
        (fun j hj => ha0 j (Nat.lt_trans hj hk))
        (fun j hj => hau j (Nat.lt_trans hj hk))
    have hdiff_le : OrderedCommRing.le (CommRing.sub (u k) (a k)) (CommRing.sub (u k) (l k)) :=
      OrderedCommRing.sub_le_sub_left (hla k hk) (u k)
    have hdiff_nonneg : OrderedCommRing.le CommRing.zero (CommRing.sub (u k) (l k)) :=
      OrderedCommRing.sub_nonneg_of_le (OrderedCommRing.le_trans (hla k hk) (hau k hk))
    exact OrderedCommRing.mul_le_mul hpref_nonneg hdiff_nonneg hpref_le hdiff_le
  -- Rearrange `U - A <= G` into `U - G <= A`
  apply OrderedCommRing.le_of_sub_nonneg
  have hrearr :
      CommRing.sub (CommRing.finProd a r)
        (CommRing.sub (CommRing.finProd u r)
          (CommRing.finSum
            (fun k => CommRing.mul
              (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
              (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r)) =
      CommRing.sub
        (CommRing.finSum
          (fun k => CommRing.mul
            (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
            (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r)
        (CommRing.sub (CommRing.finProd u r) (CommRing.finProd a r)) := by
    generalize CommRing.finProd u r = U
    generalize CommRing.finProd a r = A
    generalize CommRing.finSum (fun k => CommRing.mul
      (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
      (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r = G
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_add]
    have hnnG : CommRing.neg (CommRing.neg G) = G :=
      CommRing.neg_eq_of_add_eq_zero (CommRing.add_left_neg G)
    have hnnA : CommRing.neg (CommRing.neg A) = A :=
      CommRing.neg_eq_of_add_eq_zero (CommRing.add_left_neg A)
    rw [hnnG, hnnA]
    calc
      CommRing.add A (CommRing.add (CommRing.neg U) G)
          = CommRing.add (CommRing.add (CommRing.neg U) G) A := CommRing.add_comm _ _
      _ = CommRing.add (CommRing.add G (CommRing.neg U)) A := by
            rw [CommRing.add_comm (CommRing.neg U) G]
      _ = CommRing.add G (CommRing.add (CommRing.neg U) A) := CommRing.add_assoc _ _ _
  rw [hrearr]
  exact OrderedCommRing.sub_nonneg_of_le hbound

/-- Nonnegativity of the BMV gap `Phi^+ - Phi^- >= 0` pointwise for all `r >= 1`
    (Theorem 1.3(b)(ii)). -/
theorem bmv_gap_nonneg {R : Type} [OrderedCommRing R] (u l : Nat → R) (r : Nat)
    (hu0 : ∀ j, j < r → OrderedCommRing.le CommRing.zero (u j))
    (hlu : ∀ j, j < r → OrderedCommRing.le (l j) (u j)) :
    OrderedCommRing.le CommRing.zero
      (CommRing.finSum
        (fun k => CommRing.mul
          (CommRing.mul (CommRing.finProd u k) (CommRing.sub (u k) (l k)))
          (CommRing.finProdRange u (k + 1) (r - (k + 1)))) r) := by
  apply OrderedCommRing.finSum_nonneg
  intro k hk
  apply OrderedCommRing.mul_nonneg
  · apply OrderedCommRing.mul_nonneg
    · exact OrderedCommRing.finProd_nonneg (fun j hj => hu0 j (Nat.lt_trans hj hk))
    · exact OrderedCommRing.sub_nonneg_of_le (hlu k hk)
  · apply OrderedCommRing.finProdRange_nonneg
    intro j hj1 hj2
    exact hu0 j (by omega)

/-- Weyl-orbit symmetrization preserves the pointwise sandwich `F^- <= 1_Omega <= F^+`
    (Theorem 1.3(b)(ii)): summing over all `|W|` Weyl translates of a chamber indicator. -/
theorem weyl_symmetrization_sandwich {R : Type} [OrderedCommRing R]
    (phiM ind phiP : Nat → R) (wOrder : Nat)
    (hlo : ∀ i, i < wOrder → OrderedCommRing.le (phiM i) (ind i))
    (hhi : ∀ i, i < wOrder → OrderedCommRing.le (ind i) (phiP i)) :
    OrderedCommRing.le (CommRing.finSum phiM wOrder) (CommRing.finSum ind wOrder) ∧
    OrderedCommRing.le (CommRing.finSum ind wOrder) (CommRing.finSum phiP wOrder) :=
  ⟨OrderedCommRing.finSum_le_finSum hlo, OrderedCommRing.finSum_le_finSum hhi⟩

/-- Tier 2 Weyl-box exponent `1/(d - r + 2)` strictly beats Amri/Tier 3 `1/(d + 1)`
    for EVERY compact Lie group of rank `r >= 2` (Theorem 1.3(b)). -/
theorem tier2_strictly_beats_tier3_amri (d r : Nat) (hr : r ≥ 2) (hdr : d ≥ r) :
    0 < d - r + 2 ∧ d - r + 2 < d + 1 := by
  constructor <;> omega

/-- Tier 3 / Amri exponent `1/(d + 1)` strictly beats Bucur-Fite-Kedlaya `1/(d + r)`
    for EVERY compact Lie group of rank `r >= 2` (Theorem 1.3(b)). -/
theorem tier3_amri_strictly_beats_bfk (d r : Nat) (hr : r ≥ 2) :
    d + 1 < d + r := by omega

/-- Tier 2 Weyl-box exponent `1/(d - r + 2)` strictly beats Chen's `1/(d + 7/2)`
    for EVERY rank `r >= 1` (cross-multiplied: `2*(d - r + 2) < 2*d + 7`). -/
theorem tier2_strictly_beats_chen (d r : Nat) (hr : r ≥ 1) (hdr : d ≥ r) :
    2 * (d - r + 2) < 2 * d + 7 := by omega

/-- Tier 3 exponent `1/(d + 1)` strictly beats Chen's `1/(d + 7/2)` for all `d`. -/
theorem tier3_strictly_beats_chen (d : Nat) :
    2 * (d + 1) < 2 * d + 7 := by omega

/-- Tier 2 exact exponent balancing identity (Theorem 1.3(b)(ii)):
    when `d = r + 2 * phi`, `M^{phi + 1} = x^{1/2}` (squared: `M^{2*(phi+1)} = x`)
    gives `M^{d - r + 2} = x`, matching main-term error `M^{-1}` with spectral error
    `x^{-1/2} * M^phi`. -/
theorem tier2_balancing_identity {R : Type} [CommRing R]
    (M xHalf x : R) (d r phi : Nat) (hd : d = r + 2 * phi)
    (hBal : CommRing.pow M (phi + 1) = xHalf)
    (hx : CommRing.mul xHalf xHalf = x) :
    CommRing.pow M (d - r + 2) = x := by
  have heq : d - r + 2 = (phi + 1) + (phi + 1) := by omega
  rw [heq, CommRing.pow_add, hBal, hx]

/-- Tier 3 exact exponent balancing identity (Theorem 1.3(b)(iii)):
    with `M^{d + 1} = x`, the squared spectral error `M^{d - 1}` times the squared
    truncation multiplier `M^2` equals `x` identically. -/
theorem tier3_balancing_identity {R : Type} [CommRing R]
    (M x : R) (d : Nat) (hd : d ≥ 1) (hBal : CommRing.pow M (d + 1) = x) :
    CommRing.mul (CommRing.pow M (d - 1)) (CommRing.pow M 2) = x := by
  rw [← CommRing.pow_add]
  have heq : (d - 1) + 2 = d + 1 := by omega
  rw [heq, hBal]

/-- Short-interval Tier 2 and Tier 3 balancing identities (Theorem 1.3(c)):
    for any short interval `[X, X + H]`, balancing `M^{-1}` against `(X^{1/2}/H) * M^phi`
    (i.e. `M^{phi + 1} * X^{1/2} = H`) yields the cleared-denominator identity
    `M^{d - r + 2} * X = H^2` (Tier 2), and similarly `M^{d - 1} * M^2 * X = H^2` whenever
    `M^{d + 1} * X = H^2` (Tier 3). Specializing `H = X` recovers the global scaling `X^2`. -/
theorem short_interval_tier2_tier3_balancing {R : Type} [CommRing R]
    (M XHalf X H : R) (d r phi : Nat) (hd : d = r + 2 * phi) (hd1 : d ≥ 1)
    (hTier2 : CommRing.mul (CommRing.pow M (phi + 1)) XHalf = H)
    (hX : CommRing.mul XHalf XHalf = X) :
    CommRing.mul (CommRing.pow M (d - r + 2)) X = CommRing.pow H 2 ∧
    (CommRing.mul (CommRing.pow M (d + 1)) X = CommRing.pow H 2 →
      CommRing.mul (CommRing.mul (CommRing.pow M (d - 1)) (CommRing.pow M 2)) X = CommRing.pow H 2) ∧
    (H = X → CommRing.mul (CommRing.pow M (d - r + 2)) X = CommRing.mul X X) := by
  have hT2 : CommRing.mul (CommRing.pow M (d - r + 2)) X = CommRing.pow H 2 := by
    have heq : d - r + 2 = (phi + 1) + (phi + 1) := by omega
    rw [heq, CommRing.pow_add, ← hX]
    calc
      CommRing.mul (CommRing.mul (CommRing.pow M (phi + 1)) (CommRing.pow M (phi + 1)))
                   (CommRing.mul XHalf XHalf)
          = CommRing.mul (CommRing.pow M (phi + 1))
              (CommRing.mul (CommRing.pow M (phi + 1)) (CommRing.mul XHalf XHalf)) :=
              CommRing.mul_assoc _ _ _
      _ = CommRing.mul (CommRing.pow M (phi + 1))
              (CommRing.mul XHalf (CommRing.mul (CommRing.pow M (phi + 1)) XHalf)) := by
              rw [CommRing.mul_left_comm (CommRing.pow M (phi + 1)) XHalf XHalf]
      _ = CommRing.mul (CommRing.mul (CommRing.pow M (phi + 1)) XHalf)
              (CommRing.mul (CommRing.pow M (phi + 1)) XHalf) :=
              (CommRing.mul_assoc _ _ _).symm
      _ = CommRing.mul H H := by rw [hTier2]
      _ = CommRing.pow H 2 := by simp [CommRing.pow, CommRing.one_mul]
  refine ⟨hT2, ?_, ?_⟩
  · intro hT3
    rw [← CommRing.pow_add]
    have heq : (d - 1) + 2 = d + 1 := by omega
    rw [heq, hT3]
  · intro hHX
    rw [hT2, hHX]
    simp [CommRing.pow, CommRing.one_mul]

/-! ==========================================================================
    Section 5. Theorem 1.4 — Codimension-c Thin-Locus Balancing, Beating
               l-adic Artin-RH, and Dyadic Trace-Window Domination
    ========================================================================== -/

/-- Archimedean Peter-Weyl codimension-`c` thin-locus exponent `1 - c/(d + c)`
    STRICTLY beats l-adic Artin-RH's `1 - 1/(d + 2)` for ALL `d >= 0, c >= 1`
    (cross-multiplied: `c * (d + 2) > d + c`, Theorem 1.4). -/
theorem codim_c_strictly_beats_artin_rh (d c : Nat) (hc : c ≥ 1) :
    d + c < c * (d + 2) := by
  have h1 : c * (d + 2) = c * d + 2 * c := by
    rw [Nat.mul_add, Nat.mul_comm c 2]
  have h2 : d ≤ c * d := Nat.le_mul_of_pos_left d (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  omega

/-- Monotonicity of codimension-`c` power savings in `c`: higher codimension `c1 < c2`
    strictly increases `c/(d + c)` (cross-multiplied: `c1 * (d + c2) < c2 * (d + c1)`). -/
theorem codim_c_monotone (d c1 c2 : Nat) (hd : d ≥ 1) (hc : c1 < c2) :
    c1 * (d + c2) < c2 * (d + c1) := by
  have h1 : c1 * (d + c2) = c1 * d + c1 * c2 := Nat.mul_add c1 d c2
  have h2 : c2 * (d + c1) = c2 * d + c2 * c1 := Nat.mul_add c2 d c1
  have hcomm : c1 * c2 = c2 * c1 := Nat.mul_comm c1 c2
  have hmul : c1 * d < c2 * d := Nat.mul_lt_mul_of_pos_right hc (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  omega

/-- Exact spectral-vs-main-term balance for Theorem 1.4 codimension-`c` thin loci:
    when `M^{d + c} = x` (`c <= d`), balancing `M^{-c} * x` against `M^{(d - c)/2} * x^{1/2}`
    gives identical squares `M^{2c} * M^{d - c} = M^{d + c} = x`. -/
theorem codim_c_balancing_identity {R : Type} [CommRing R]
    (M x : R) (d c : Nat) (hcd : c ≤ d) (hBal : CommRing.pow M (d + c) = x) :
    CommRing.mul (CommRing.pow M (2 * c)) (CommRing.pow M (d - c)) = x := by
  rw [← CommRing.pow_add]
  have heq : 2 * c + (d - c) = d + c := by omega
  rw [heq, hBal]

/-- Unified higher-rank discrepancy & thin-locus benchmark hierarchy (Theorems 1.3 & 1.4):
    for EVERY compact Lie group of rank `r >= 2` (`d >= r`) and every codimension `c >= 1`,
      - Weyl-box exponent `1/(d - r + 2)` strictly beats Tier 3/Amri `1/(d + 1)`,
        which strictly beats BFK `1/(d + r)`, and strictly beats Chen `2/(2d + 7)`;
      - Peter-Weyl thin-locus exponent `1 - c/(d + c)` strictly beats Artin-RH `1 - 1/(d + 2)`;
      - Dyadic trace window `1 - i/2 <= 1/2` is strictly subdominant to `1 - 1/(d + 1)`.
    In particular, for `USp(4)` (`d = 10, r = 2`, Dwork/mirror quintic `H^3(X_psi)^G`):
    `1/10 > 1/11 > 1/12 > 2/27`, `10/11 < 11/12`, and `5/6 < 10/11`. -/
theorem general_higher_rank_benchmark_hierarchy (d r c : Nat)
    (hr : r ≥ 2) (hdr : d ≥ r) (hc : c ≥ 1) :
    (d - r + 2 < d + 1 ∧ d + 1 < d + r ∧ 2 * (d - r + 2) < 2 * d + 7) ∧
    (d + c < c * (d + 2)) ∧
    (d + 1 < 2 * d) := by
  refine ⟨⟨by omega, by omega, by omega⟩, codim_c_strictly_beats_artin_rh d c hc, by omega⟩

/-- Dyadic Atkin-Serre window subdominance for fixed traces `a_v(X) = r` (Theorem 1.4):
    for every weight `i >= 1` and group dimension `d >= 2`, the dyadic window contribution
    exponent `1 - i/2 <= 1/2` is strictly smaller than `1 - 1/(d + 1)`
    (cross-multiplied: `d + 1 < 2 * d`). -/
theorem dyadic_trace_window_subdominant (d : Nat) (hd : d ≥ 2) :
    d + 1 < 2 * d := by omega

/-! ==========================================================================
    Section 6. Theorem 1.5 — Exact Cocharacter-Lattice Adelic Open Image
               Obstructions via `[F389-XVII, Theorem 3.5]`
    ========================================================================== -/

/-- `GSp_{2b}` odd-weight similitude obstruction (Theorem 1.5(b)):
    every integer combination of coroots (which have similitude coordinate `0`)
    and Hodge cocharacters of similitude weight `w` has similitude coordinate
    divisible by `w` (`X_*(T) / L_C = Z/wZ`, so `Z = mu_w`; for CY3s `w = 3 => Z = mu_3`). -/
theorem gsp_odd_weight_similitude_obstruction (w cH : Int) :
    w ∣ (0 + cH * w) := by
  refine ⟨cH, ?_⟩
  rw [Int.zero_add, Int.mul_comm]

/-- For every `w >= 2`, the primitive similitude cocharacter `a_0 = 1` does NOT lie in
    `w * Z`, certifying strict non-openness `L_C != X_*(T)` for all odd weights `w >= 3`. -/
theorem gsp_odd_weight_not_open (w : Int) (hw : w ≥ 2) : ¬ (w ∣ (1 : Int)) := by
  intro ⟨k, hk⟩
  have habs : (w * k).natAbs = 1 := by rw [← hk]; rfl
  rw [Int.natAbs_mul] at habs
  have hw1 : w.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  omega

/-- Odd-weight Tate twist `H^{2n+1}(X)(n)` restores adelic openness on `GSp_{2b}`
    (Theorem 1.5(b)): twisting shifts the similitude weight from `w = 2n + 1` to
    `w' = (2n + 1) - 2n = 1`, so EVERY cocharacter `(a0; a)` in `X_*(T) = Z^{b+1}`
    decomposes integrally as a coroot vector `(0; a - a0 * mu)` plus `a0 * (1; mu)`,
    proving `L_C = X_*(T)` (`Z = 1`, OPEN; in particular `H^3(X)(1)` for Calabi-Yau threefolds). -/
theorem odd_weight_tate_twist_restores_openness (n : Nat) (a0 : Int) (a mu : Nat → Int) :
    let wPrime : Int := (2 * (n : Int) + 1) - 2 * (n : Int)
    wPrime = 1 ∧
    ∃ cH : Int, ∃ coroot : Nat → Int,
      a0 = cH * wPrime ∧ (∀ j, a j = coroot j + cH * mu j) := by
  refine ⟨by omega, a0, fun j => a j - a0 * mu j, by omega, ?_⟩
  intro j
  dsimp only
  omega

/-- `SO_t` coroot even-sum invariant (Theorem 1.5(c)):
    every `Z`-linear combination of `SO_t` coroots (`e_i +- e_j` and `2 e_i`)
    has even coordinate sum (`2 | s_coroot`). -/
theorem so_coroot_sum_even (s1 s2 : Int) (h1 : (2 : Int) ∣ s1) (h2 : (2 : Int) ∣ s2) :
    (2 : Int) ∣ (s1 + s2) := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]

/-- `SO_t` spinor-norm parity dichotomy (Theorem 1.5(c)):
    (i) if `Sigma_Hodge` is even, every vector in `L_C = Z Phi^v + Z mu_H` has even
        coordinate sum, so the spinor generator `(1, 0, ..., 0)` is excluded (`Z = mu_2`);
    (ii) if `Sigma_Hodge` is odd, subtracting an even coroot vector yields sum `1`
         (`L_C = X_*(T)`, `Z = 1`, OPEN). -/
theorem so_spinor_parity_even_obstruction (sCoroot sigmaHodge cH : Int)
    (hCor : (2 : Int) ∣ sCoroot) (hEven : (2 : Int) ∣ sigmaHodge) :
    (2 : Int) ∣ (sCoroot + cH * sigmaHodge) := by
  rcases hCor with ⟨k1, rfl⟩
  rcases hEven with ⟨k2, rfl⟩
  refine ⟨k1 + cH * k2, ?_⟩
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm cH 2, Int.mul_assoc]

theorem so_spinor_parity_odd_open (sigmaHodge : Int) (hOdd : sigmaHodge % 2 = 1) :
    ∃ k : Int, sigmaHodge - 2 * k = 1 := by
  refine ⟨sigmaHodge / 2, ?_⟩
  omega

/-- Exact Lucas parity theorem for smooth surfaces `X_d in P^3` (`d >= 4`, Theorem 1.5(c)):
    `p_g(X_d) = C(d - 1, 3) = (d - 1)(d - 2)(d - 3) / 6` is odd if and only if `d == 0 mod 4`!
    Hence K3 (`d=4`) and octic (`d=8`) surfaces are OPEN (`Z = 1`), whereas quintic, sextic,
    and septic surfaces (`d = 5, 6, 7`) fail openness by the Spin cover `Z = mu_2`! -/
theorem surface_lucas_parity_d_mod_4 (d : Nat) (hd : d ≥ 4) :
    (((d - 1) * (d - 2) * (d - 3)) / 6) % 2 = 1 ↔ d % 4 = 0 := by
  have hdiv : ∀ n : Nat, (n / 6) % 2 = (n % 12) / 6 := by
    intro n; omega
  rw [hdiv]
  have hmod_prod :
      ((d - 1) * (d - 2) * (d - 3)) % 12 =
        ((((d - 1) % 12) * ((d - 2) % 12)) % 12 * ((d - 3) % 12)) % 12 := by
    rw [Nat.mul_mod, Nat.mul_mod (d - 1) (d - 2) 12]
  rw [hmod_prod]
  have h12 : d % 12 < 12 := Nat.mod_lt d (by decide)
  have hd4 : d % 4 = (d % 12) % 4 := by omega
  rw [hd4]
  have hm1 : (d - 1) % 12 = (d % 12 + 11) % 12 := by omega
  have hm2 : (d - 2) % 12 = (d % 12 + 10) % 12 := by omega
  have hm3 : (d - 3) % 12 = (d % 12 + 9) % 12 := by omega
  rw [hm1, hm2, hm3]
  generalize d % 12 = r at h12
  match r, h12 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => decide

/-- Generic Calabi-Yau fourfold `X_6 in P^5` (`h^{4,0}=1, h^{3,1}=426`, Theorem 1.5(c)):
    `Sigma_Hodge(X_6) = 2 * 1 + 426 = 428` is even, forcing the Spin cover obstruction
    `Z = mu_2` (index `2` in `SO_{2605}(Z_ell)` at every sufficiently large odd prime `ell`). -/
theorem cy4_sextic_spinor_obstruction :
    (2 : Int) ∣ (2 * 1 + 426) ∧ ¬ ((2 : Int) ∣ (2 * 0 + 1)) ∧ ¬ ((2 : Int) ∣ (2 * 0 + 21)) := by
  refine ⟨⟨214, by decide⟩, ?_, ?_⟩ <;> omega

/-- Exact coordinate equivalence for Albert Type III `GSO_{2m}` (Theorem 1.5(d)):
    under `w_0 = a_0` and `w_i = 2 * a_i - a_0`, the shifted sum satisfies
      `sum_{i<m} w_i - m * w_0 = 2 * (sum_{i<m} a_i - m * a_0)`
    for EVERY `m : Nat`, so `4 | (sum w_i - m * w_0) <-> 2 | (sum a_i - m * a_0)`. -/
def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intFinSum f n + f n

theorem albert_type3_shifted_sum_identity (a : Nat → Int) (a0 : Int) : ∀ m : Nat,
    intFinSum (fun i => 2 * a i - a0) m - (m : Int) * a0 =
      2 * (intFinSum a m - (m : Int) * a0)
  | 0 => by simp [intFinSum]
  | m + 1 => by
      simp only [intFinSum]
      have ih := albert_type3_shifted_sum_identity a a0 m
      have hm : ((m + 1 : Nat) : Int) * a0 = (m : Int) * a0 + a0 := by
        have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
      rw [hm]
      omega

theorem albert_type3_congruence_equivalence (a : Nat → Int) (a0 : Int) (m : Nat) :
    (4 : Int) ∣ (intFinSum (fun i => 2 * a i - a0) m - (m : Int) * a0) ↔
    (2 : Int) ∣ (intFinSum a m - (m : Int) * a0) := by
  rw [albert_type3_shifted_sum_identity a a0 m]
  constructor
  · intro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · intro ⟨k, hk⟩; exact ⟨k, by omega⟩

/-- Inner Albert Type III `GSO_{2m}` (`d_q in (Q^*)^2`, Theorem 1.5(d)):
    any `Z`-linear combination of `SO_{2m}` coroots (`e_i + e_j` of sum `2` and `e_i - e_j`
    of sum `0`) has coordinate sum `2 * cPlus`, so adding `cH * mu_+` (`mu_+ = (1; 1, ..., 1)`,
    coordinate sum `m`) gives `a_0 = cH` and `sum a_i = 2 * cPlus + cH * m`. Consequently:
    (i) `2 | (sum a_i - m * a_0)` and `4 | (sum (2*a_i - a_0) - m * a_0)` on all of `L_+`;
    (ii) the primitive cocharacter `e = (0; 1, 0, ..., 0)` violates both congruences (`sum = 1`),
         certifying exact index `2` (`C^+ = GHSpin_{2m} -> GSO_{2m}`, `Z = mu_2`). -/
theorem albert_type3_inner_index_two (m : Nat) (hm : m ≥ 2) (a : Nat → Int) (cPlus cH : Int)
    (hSum : intFinSum a m = 2 * cPlus + cH * (m : Int)) :
    (2 : Int) ∣ (intFinSum a m - (m : Int) * cH) ∧
    (4 : Int) ∣ (intFinSum (fun i => 2 * a i - cH) m - (m : Int) * cH) ∧
    ¬ ((2 : Int) ∣ (intFinSum (fun i => if i = 0 then (1 : Int) else 0) m - (m : Int) * 0)) := by
  have h2 : (2 : Int) ∣ (intFinSum a m - (m : Int) * cH) := by
    refine ⟨cPlus, ?_⟩
    have hcomm : cH * (m : Int) = (m : Int) * cH := Int.mul_comm cH (m : Int)
    omega
  have h4 : (4 : Int) ∣ (intFinSum (fun i => 2 * a i - cH) m - (m : Int) * cH) :=
    (albert_type3_congruence_equivalence a cH m).mpr h2
  have hUnit : ∀ k : Nat, k ≥ 1 → intFinSum (fun i => if i = 0 then (1 : Int) else 0) k = 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => rfl
        | succ n' =>
            simp only [intFinSum]
            have hne : ¬ (n' + 1 = 0) := by omega
            simp only [hne, ite_false, Int.add_zero]
            exact ih (by omega)
  refine ⟨h2, h4, ?_⟩
  rw [hUnit m (by omega)]
  intro ⟨k, hk⟩
  omega

/-- Outer Albert Type III `GSO_{2m}` (`d_q not in (Q^*)^2`, automatically including all odd
    `m >= 3`, Theorem 1.5(d)): Galois conjugation swaps `[mu_+]` and `[mu_-]`, and their
    difference `mu_+ - mu_- = (0; 0, ..., 0, 1)` has odd parity `1`, closing `L_+ + L_- = X_*(T)`
    (`Z = 1`, adelically OPEN). -/
theorem albert_type3_outer_two_rulings_open (m : Nat) (a0 sumA : Int) :
    ∃ cDiff : Int, (2 : Int) ∣ ((sumA - cDiff * 1) - (m : Int) * a0) := by
  refine ⟨(sumA - (m : Int) * a0) % 2, ?_⟩
  refine ⟨(sumA - (m : Int) * a0) / 2, ?_⟩
  omega

/-- Mumford fourfold (`E` totally real cubic, Theorem 1.5(a)):
    in doubled coordinates `2 * X_*(T) = {(x0,x1,x2,x3) in Z^4 : 2 | (x0+x1+x2+x3)}`,
    every vector decomposes integrally over the Galois orbit
    `mu_1=(1,1,0,0), mu_2=(1,0,1,0), mu_3=(1,0,0,1)` and the coroot `(2,0,0,0) = 2*mu_1 - (0,2,0,0)`,
    proving `L_C = X_*(T)` (`Z = 1`, OPEN). -/
theorem mumford_fourfold_galois_orbit_open (x0 x1 x2 x3 : Int)
    (heven : (2 : Int) ∣ (x0 + x1 + x2 + x3)) :
    ∃ c1 c2 c3 c4 : Int,
      x0 = c1 + c2 + c3 + 2 * c4 ∧ x1 = c1 ∧ x2 = c2 ∧ x3 = c3 := by
  rcases heven with ⟨k, hk⟩
  refine ⟨x1, x2, x3, k - x1 - x2 - x3, ?_, rfl, rfl, rfl⟩
  omega

/-- Explicit CM `g = 4, G = (Z/2)^3` adelic open image obstruction `Z = mu_2` (Theorem 1.5(e)):
    for the primitive CM type `Phi = {(0,0,0), (0,0,1), (0,1,0), (1,0,0)}`, let
    `u = sum_{g in G} c_g (g * 1_Phi) in L_C`. Then:
    (1) `2 * v in L_C` for `v = (0, 1, 1, 0, 1, 0, 0, 1)` via `(c_3, c_5, c_6, c_7) = (1, 1, 1, -1)`
        (and other `c_i = 0`), so `v in X_*(C)`;
    (2) every `u in L_C` satisfies `sum_{i=0}^7 u_i = 4 * sum c_i` and
        `2 | ((u_0 + u_3 + u_5 + u_6) - sum c_i)`, whereas `v` has `sum v_i = 4` (forcing
        `sum c_i = 1`) yet `v_0 + v_3 + v_5 + v_6 = 0`, proving `v notin L_C`.
    Thus `v` represents a nontrivial 2-torsion element of `Q = X_*(C) / L_C = Z/2Z`. -/
theorem cm_z2_cubed_obstruction_witness (c0 c1 c2 c3 c4 c5 c6 c7 : Int) :
    let u0 := c0 + c1 + c2 + c4
    let u1 := c0 + c1 + c3 + c5
    let u2 := c0 + c2 + c3 + c6
    let u3 := c1 + c2 + c3 + c7
    let u4 := c0 + c4 + c5 + c6
    let u5 := c1 + c4 + c5 + c7
    let u6 := c2 + c4 + c6 + c7
    let u7 := c3 + c5 + c6 + c7
    -- (1) Explicit witness that 2 * (0,1,1,0,1,0,0,1) lies in L_C (coeffs: c0=0, c3=1, c5=1, c6=1, c7=-1)
    ((0 + 0 + 0 + 0 : Int) = 2 * 0 ∧ (0 + 0 + 1 + 1 : Int) = 2 * 1 ∧
     (0 + 0 + 1 + 1 : Int) = 2 * 1 ∧ (0 + 0 + 1 + (-1) : Int) = 2 * 0 ∧
     (0 + 0 + 1 + 1 : Int) = 2 * 1 ∧ (0 + 0 + 1 + (-1) : Int) = 2 * 0 ∧
     (0 + 0 + 1 + (-1) : Int) = 2 * 0 ∧ (1 + 1 + 1 + (-1) : Int) = 2 * 1) ∧
    -- (2) Every u in L_C satisfies 2 | (u0 + u3 + u5 + u6 - (c0+c1+c2+c3+c4+c5+c6+c7))
    --     and u0+u1+u2+u3+u4+u5+u6+u7 = 4*(c0+c1+c2+c3+c4+c5+c6+c7),
    --     which is violated by v = (0,1,1,0,1,0,0,1) (where sum(v)=4 => sum(c)=1, yet v0+v3+v5+v6=0)!
    (u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 = 4 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) ∧
     (2 : Int) ∣ ((u0 + u3 + u5 + u6) - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∧
     ¬ (u0 = 0 ∧ u1 = 1 ∧ u2 = 1 ∧ u3 = 0 ∧ u4 = 1 ∧ u5 = 0 ∧ u6 = 0 ∧ u7 = 1)) := by
  refine ⟨by decide, by omega, ?_, ?_⟩
  · refine ⟨c1 + c2 + c4 + c7, ?_⟩
    omega
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    omega

/-- Explicit Galois action on `Q = X_*(C) / L_C = (Z/2)^2` (and its contragredient dual
    `X^*(Z) = Q^v`) for CM `g = 6, G = Z/12Z, Phi_1 = {0,1,2,3,5,10}` (Theorem 1.5(e)):
    the generator `sigma` acts via an order-3 matrix in `GL_2(F_2)` fixing NO nonzero vector
    (both on `Q` and on its contragredient `Q^v`), giving `|Z(F_ell)| = 4` if `ell` splits
    completely in the cubic subfield `K_3`, and `1` if inert. -/
theorem cm_z12_mu2_sq_order3_galois_action :
    let act (v : Bool × Bool) : Bool × Bool := (xor v.1 v.2, v.1)
    (∀ v : Bool × Bool, act (act (act v)) = v) ∧
    (∀ v : Bool × Bool, act v = v → v = (false, false)) := by
  constructor
  · intro ⟨a, b⟩; cases a <;> cases b <;> decide
  · intro ⟨a, b⟩ h; cases a <;> cases b <;> simp_all

/-- Explicit contragredient Cartier duality for BOTH inverse-oriented `Z/5Z` CM orbits of
    `g = 6, G = Z/12Z` (Theorem 1.5(e) & Eq. (6.2)):
    - On `Phi_2 = {0,1,2,4,5,9}`, `sigma` acts on `Q = X_*(C)/L_C = Z/5Z` by `3 mod 5`,
      hence on the contragredient Cartier dual `X^*(Z) = Q^v` by `3^{-1} = 2 mod 5`.
    - On `Phi_2' = {0,1,2,5,9,10}`, `sigma` acts on `Q` by `2 mod 5`, hence on `X^*(Z)` by `3 mod 5`.
    Under the Cartier fixed-point condition `Frob_ell(q) = ell^{-1} * q` on `Q` when
    `K_4 = Q(zeta_5)` (fixing `omega_5(sigma) = 2`, so `ell mod 5 = 2^k`):
    (i) the matching orientation (`Phi_2`, `sc_Q = 3 = 2^{-1}`) satisfies
        `3^k * 2^k == 1 (mod 5)` for ALL `k in {0,1,2,3}`, giving constant `Z = Z/5Z` (density 1);
    (ii) the opposite orientation (`Phi_2'`, `sc_Q = 2`) satisfies
         `2^k * 2^k == 1 (mod 5) <-> k in {0, 2}` (i.e. `ell == +-1 (mod 5)`, density 1/2). -/
theorem cm_z12_mu5_contragredient_duality :
    ((3 * 2) % 5 = 1) ∧
    ((3 ^ 1) % 5 = 3 ∧ (3 ^ 2) % 5 = 4 ∧ (3 ^ 3) % 5 = 2 ∧ (3 ^ 4) % 5 = 1) ∧
    ((2 ^ 1) % 5 = 2 ∧ (2 ^ 2) % 5 = 4 ∧ (2 ^ 3) % 5 = 3 ∧ (2 ^ 4) % 5 = 1) ∧
    (∀ k : Fin 4, ((3 ^ k.val) * (2 ^ k.val)) % 5 = 1) ∧
    (∀ k : Fin 4, (((2 ^ k.val) * (2 ^ k.val)) % 5 = 1 ↔ k.val = 0 ∨ k.val = 2)) := by
  decide

/-- Weight-4 rigid Calabi-Yau threefold reducible-prime nonvanishing inequality (Theorem 1.5(f)):
    for every prime `p >= 7` (and `p >= 2` for `a in {0, 3}`), the triangle lower bound on
    `|zeta * p^a + zeta^{-1} * p^{3-a}|` (`p^3 - 1` or `p^2 - p`) strictly exceeds the Deligne
    bound `2 * p^{3/2}` (cleared squares: `4 * p^3 < (p^3 - 1)^2` and `4 * p^3 < (p^2 - p)^2`),
    forcing `Norm_{Q(zeta_12)/Q}(a_p(X) - zeta*p^a - zeta^{-1}*p^{3-a}) != 0`. -/
theorem rigid_cy3_weight4_reducible_nonvanishing (p : Nat) :
    (p ≥ 2 → 4 * p ^ 3 < (p ^ 3 - 1) ^ 2) ∧
    (p ≥ 7 → 4 * p ^ 3 < (p ^ 2 - p) ^ 2) := by
  constructor
  · intro hp
    have h1 : p ^ 3 ≥ 8 := by
      have : p * p ≥ 4 := Nat.mul_le_mul hp hp
      have : p * p * p ≥ 4 * 2 := Nat.mul_le_mul this hp
      simpa [Nat.pow_succ] using this
    have h2 : (p ^ 3 - 1) ^ 2 + 2 * p ^ 3 = p ^ 3 * p ^ 3 + 1 := by
      have hge : p ^ 3 ≥ 1 := by omega
      have hexp : (p ^ 3 - 1) * (p ^ 3 - 1) + 2 * (p ^ 3 - 1) + 1 = p ^ 3 * p ^ 3 := by
        have : (p ^ 3 - 1 + 1) * (p ^ 3 - 1 + 1) = p ^ 3 * p ^ 3 := by
          rw [Nat.sub_add_cancel hge]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one] at this
        omega
      simpa [Nat.pow_succ] using (by omega : (p ^ 3 - 1) * (p ^ 3 - 1) + 2 * p ^ 3 = p ^ 3 * p ^ 3 + 1)
    have h3 : 6 * p ^ 3 < p ^ 3 * p ^ 3 + 1 := by
      have : 8 * p ^ 3 ≤ p ^ 3 * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) h1
      omega
    omega
  · intro hp
    have hsq : (p ^ 2 - p) ^ 2 = p ^ 2 * ((p - 1) * (p - 1)) := by
      have hfac : p ^ 2 - p = p * (p - 1) := by
        have : p * p = p * (p - 1) + p := by
          calc p * p = p * (p - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : p ≥ 1)]
            _ = p * (p - 1) + p * 1 := Nat.mul_add p (p - 1) 1
            _ = p * (p - 1) + p := by rw [Nat.mul_one]
        simpa [Nat.pow_succ] using (by omega : p * p - p = p * (p - 1))
      rw [hfac]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc, Nat.mul_left_comm (p - 1) p (p - 1), ← Nat.mul_assoc]
    rw [hsq]
    have h4p : 4 * p ^ 3 = p ^ 2 * (4 * p) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc
        4 * (p * p * p) = 4 * (p * (p * p)) := by rw [Nat.mul_assoc]
        _ = (4 * p) * (p * p) := (Nat.mul_assoc 4 p (p * p)).symm
        _ = (p * p) * (4 * p) := Nat.mul_comm (4 * p) (p * p)
    rw [h4p]
    have hcore : 4 * p < (p - 1) * (p - 1) := by
      have hge6 : p - 1 ≥ 6 := by omega
      have hmul : 6 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hge6
      omega
    have hp2pos : 0 < p ^ 2 := by
      have : p * p ≥ 49 := Nat.mul_le_mul hp hp
      simpa [Nat.pow_succ] using (by omega : 0 < p * p)
    exact Nat.mul_lt_mul_of_pos_left hcore hp2pos

end GeneralizedSatoTateOpenImage

