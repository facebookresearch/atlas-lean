/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Random averaging in `ℓ₁(ℤ)`: definitions

Section 4 of the paper. A random vector uniform on an admissible product set
`A = A₀ × ⋯ × A_{n-1} ⊆ ℤⁿ` is replaced by counting over `Fintype.piFinset A`. For a
sequence `x : ℕ → ℤ`, `averaged p f x k` is `f_{A,p,k}` of the paper,
`t ↦ E_b f(t + ∑_{j<k} b_j x_j)`, defined by the recursion
`f_{k+1}(t) = (1 - p) f_k(t) + p f_k(t + x_k)`.

Functions in `ℓ₁(ℤ)` are plain functions `ℤ → ℝ` with `Summable`; `IsProbMass` bundles
nonnegativity, summability and total mass one. The condition "`log₂ f` is `η`-Lipschitz" is
stated multiplicatively (`IsLogLipschitz`), because `Real.logb 2 0 = 0` would make the
logarithmic form hold for indicator functions, for which Theorem 4.2 of the paper is false.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- Extend a vector of `ℤⁿ` by zeros to a sequence. -/
def extZ {n : ℕ} (x : Fin n → ℤ) : ℕ → ℤ :=
  fun k => if h : k < n then x ⟨k, h⟩ else 0

/-- **The averaged function** `f_{A,p,k}` of the paper (formula (4.1)), by recursion:
`averaged p f x 0 = f` and
`averaged p f x (k + 1) t = (1 - p) averaged p f x k t + p averaged p f x k (t + x k)`. -/
noncomputable def averaged (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) : ℕ → ℤ → ℝ
  | 0 => f
  | k + 1 => fun t => (1 - p) * averaged p f x k t + p * averaged p f x k (t + x k)

/-- Closed form of `averaged`: for every real `p`, `averaged p f x k t` is the sum over
`v : Fin k → Bool` of `wWeight (fun _ => p) v * f (t + ∑ j, if v j then x j else 0)`; for
`p ∈ [0, 1]` this is the expectation of `f (t + ∑_{j<k} b_j x_j)` for independent
Bernoulli(`p`) variables `b_j`. -/
theorem averaged_eq_sum (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    averaged p f x k t =
      ∑ v : Fin k → Bool, wWeight (fun _ => p) v * f (t + ∑ j : Fin k, if v j then x j else 0) := by
  induction k generalizing t with
  | zero => simp [averaged, wWeight]
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [averaged, ih, Fintype.sum_bool, Fin.snocEquiv_apply, wWeight,
      Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [mul_sum, mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun v _ => ?_
      rw [show t + x k + ∑ j : Fin k, (if v j then x j else 0) =
        t + (∑ j : Fin k, (if v j then x j else 0) + x k) by ring]
      ring
    · refine sum_congr rfl fun v _ => ?_
      ring

/-- Averaging in two stages: `k` further steps applied to the `a`-step average along the
shifted sequence give the `(a + k)`-step average. -/
theorem averaged_add (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (a k : ℕ) :
    averaged p f x (a + k) = averaged p (averaged p f x a) (fun i => x (a + i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    change (1 - p) * averaged p f x (a + k) t + p * averaged p f x (a + k) (t + x (a + k)) = _
    rw [ih]
    rfl

/-- `averaged p f x k` only depends on `x 0, …, x (k - 1)`. -/
theorem averaged_congr (p : ℝ) (f : ℤ → ℝ) {x y : ℕ → ℤ} {k : ℕ} (h : ∀ i < k, x i = y i) :
    averaged p f x k = averaged p f y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [averaged]
    rw [ih fun i hi => h i (by omega), h k (by omega)]

/-- A probability mass function on `ℤ`: `f` is nonnegative and summable with `∑' t, f t = 1`. -/
structure IsProbMass (f : ℤ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  summable : Summable f
  tsum_eq_one : ∑' t, f t = 1

/-- `log₂ f` is `η`-Lipschitz, in multiplicative form: for every `t`,
`f (t + 1) ≤ 2 ^ η * f t` and `f t ≤ 2 ^ η * f (t + 1)`. -/
def IsLogLipschitz (η : ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ t, f (t + 1) ≤ (2 : ℝ) ^ η * f t ∧ f t ≤ (2 : ℝ) ^ η * f (t + 1)

/-- For a nonnegative function, the log-Lipschitz property persists when the constant grows. -/
theorem IsLogLipschitz.mono {η η' : ℝ} {f : ℤ → ℝ} (h : IsLogLipschitz η f) (hf : ∀ t, 0 ≤ f t)
    (hη : η ≤ η') : IsLogLipschitz η' f := by
  have h2 : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ η' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη
  exact fun t => ⟨(h t).1.trans (mul_le_mul_of_nonneg_right h2 (hf t)),
    (h t).2.trans (mul_le_mul_of_nonneg_right h2 (hf (t + 1)))⟩

/-- Averaging with a weight `p ∈ [0, 1]` maps probability mass functions to probability mass
functions. -/
theorem IsProbMass.averaged {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ}
    (hf : IsProbMass f) (x : ℕ → ℤ) (k : ℕ) : IsProbMass (averaged p f x k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    refine ⟨fun t => ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hp₁) (ih.nonneg _)) (mul_nonneg hp₀ (ih.nonneg _))
    · exact (ih.summable.mul_left (1 - p)).add
        ((ih.summable.comp_injective (add_left_injective (x k))).mul_left p)
    · change ∑' t, ((1 - p) * RandomBernoulliMatrices.averaged p f x k t +
        p * RandomBernoulliMatrices.averaged p f x k (t + x k)) = 1
      have hs1 : Summable fun t => (1 - p) * RandomBernoulliMatrices.averaged p f x k t :=
        ih.summable.mul_left (1 - p)
      have hs2 : Summable fun t => p * RandomBernoulliMatrices.averaged p f x k (t + x k) :=
        (ih.summable.comp_injective (add_left_injective (x k))).mul_left p
      have hshift : ∑' t, RandomBernoulliMatrices.averaged p f x k (t + x k) =
          ∑' t, RandomBernoulliMatrices.averaged p f x k t :=
        (Equiv.addRight (x k)).tsum_eq _
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, hshift, ih.tsum_eq_one]
      ring

/-- Averaging a nonnegative function with weights in `[0, 1]` gives a nonnegative function. -/
theorem averaged_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ} (hf₀ : ∀ t, 0 ≤ f t)
    (x : ℕ → ℤ) (k : ℕ) (t : ℤ) : 0 ≤ averaged p f x k t := by
  induction k generalizing t with
  | zero => exact hf₀ t
  | succ k ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hp₁) (ih _)) (mul_nonneg hp₀ (ih _))

/-- Averaging with a weight `p ∈ [0, 1]` preserves the `η`-log-Lipschitz property of a
nonnegative function. -/
theorem IsLogLipschitz.averaged {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {η : ℝ} {f : ℤ → ℝ}
    (hf : IsLogLipschitz η f) (hf₀ : ∀ t, 0 ≤ f t) (x : ℕ → ℤ) (k : ℕ) :
    IsLogLipschitz η (averaged p f x k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro t
    have hn := averaged_nonneg hp₀ hp₁ hf₀ x k
    have e : t + 1 + x k = t + x k + 1 := by ring
    have h1 := ih t
    have h2 := ih (t + x k)
    have hp₁' : 0 ≤ 1 - p := sub_nonneg.2 hp₁
    simp only [RandomBernoulliMatrices.averaged, e]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 hp₁', mul_le_mul_of_nonneg_left h2.1 hp₀]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 hp₁', mul_le_mul_of_nonneg_left h2.2 hp₀]

/-- Every value of a probability mass function is at most one. -/
theorem IsProbMass.le_one {f : ℤ → ℝ} (hf : IsProbMass f) (t : ℤ) : f t ≤ 1 := by
  rw [← hf.tsum_eq_one]
  exact hf.summable.le_tsum t fun j _ => hf.nonneg j

/-- The square of a probability mass function on `ℤ` is summable. -/
theorem IsProbMass.summable_sq {f : ℤ → ℝ} (hf : IsProbMass f) : Summable fun t => f t ^ 2 := by
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) hf.summable
  nlinarith [hf.nonneg t, hf.le_one t]

/-- **`(N, n, K, δ)`-admissible sets** (Section 4 of the paper), in explicit form, with
`0`-based indices: for every `i` with `i + 1 ≤ δ n`, `A i = [a, b] ∪ [-b, -a]` for integers
`a > N` and `b` with `b - a + 1 ≥ N`; for every other `i`, `A i = [-R, R]` for an integer
`R ≥ N`; `∏ i, |A i| ≤ (K N)ⁿ`; and every element of every `A i` is less than `n N`. -/
structure IsAdmissible (N n : ℕ) (K δ : ℝ) (A : Fin n → Finset ℤ) : Prop where
  small_coord : ∀ i : Fin n, ((i : ℕ) + 1 : ℝ) ≤ δ * n →
    ∃ a b : ℤ, (N : ℤ) < a ∧ (N : ℤ) ≤ b - a + 1 ∧ A i = Icc a b ∪ Icc (-b) (-a)
  large_coord : ∀ i : Fin n, δ * n < (i : ℕ) + 1 → ∃ R : ℤ, (N : ℤ) ≤ R ∧ A i = Icc (-R) R
  card_prod : (∏ i, ((A i).card : ℝ)) ≤ (K * N) ^ n
  lt_mul : ∀ i, ∀ z ∈ A i, z < n * N

/-- A finite disjoint union of integer intervals of cardinality at least `N` each. -/
def IsLongIntervalUnion (N : ℕ) (S : Finset ℤ) : Prop :=
  ∃ I : Finset (ℤ × ℤ), (∀ ab ∈ I, N ≤ (Icc ab.1 ab.2).card) ∧
    (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun ab => Icc ab.1 ab.2) ∧
    S = I.biUnion fun ab => Icc ab.1 ab.2

/-- Each coordinate set of an admissible product set is a disjoint union of integer intervals of
cardinality at least `N`. -/
theorem IsAdmissible.isLongIntervalUnion {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : IsAdmissible N n K δ A) (i : Fin n) : IsLongIntervalUnion N (A i) := by
  rcases le_or_gt ((i : ℕ) + 1 : ℝ) (δ * n) with hi | hi
  · obtain ⟨a, b, ha, hab, hAi⟩ := hA.small_coord i hi
    refine ⟨{(a, b), (-b, -a)}, ?_, ?_, ?_⟩
    · intro ab hab'
      simp only [mem_insert, mem_singleton] at hab'
      rcases hab' with rfl | rfl <;> simp only [Int.card_Icc] <;> omega
    · intro u hu v hv huv
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      simp only [Function.onFun]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact disjoint_left.2 fun z hz1 hz2 => by
          simp only [mem_Icc] at hz1 hz2; omega
      · exact disjoint_left.2 fun z hz1 hz2 => by
          simp only [mem_Icc] at hz1 hz2; omega
      · exact absurd rfl huv
    · rw [hAi, biUnion_insert, singleton_biUnion]
  · obtain ⟨R, hR, hAi⟩ := hA.large_coord i hi
    refine ⟨{(-R, R)}, ?_, ?_, ?_⟩
    · intro ab hab'
      rw [mem_singleton] at hab'
      subst hab'
      simp only [Int.card_Icc]
      omega
    · rw [coe_singleton]
      exact Set.pairwiseDisjoint_singleton _ _
    · rw [hAi, singleton_biUnion]

/-- If `A` is `(N, n, K, δ)`-admissible and `i + 1 ≤ δ n`, every element of `A i` has absolute
value larger than `N`. -/
theorem IsAdmissible.lt_abs {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : IsAdmissible N n K δ A) {i : Fin n} (hi : ((i : ℕ) + 1 : ℝ) ≤ δ * n) {z : ℤ}
    (hz : z ∈ A i) : (N : ℤ) < |z| := by
  obtain ⟨a, b, ha, -, hAi⟩ := hA.small_coord i hi
  rw [hAi, mem_union, mem_Icc, mem_Icc] at hz
  rw [_root_.lt_abs]
  omega

end MathlibExt.Probability.RandomBernoulliMatrices
