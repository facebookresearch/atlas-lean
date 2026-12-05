/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalityPacking
import CSLibExtTest.MachineLearning.OptimisticOptimization.NoisyEvaluationsTests

/-!
# Tests for the near-optimality dimension through packing numbers

* On a one-point space, for every family of measures on `[0, 1]`, every dissimilarity and every
  `c ≥ 0`, the packing numbers of `X_{cε}` are `1` and the near-optimality dimension is `0`; the
  bound `N ≤ ε ^ (-d')` of the dimension then holds for every `d' > 0`.
* For a family of probability measures and `c < 0`, the sets `X_{cε}` are empty, their packing
  numbers are `0`, and the dimension is `0`.
* The two arms of `twoArmLaws`, a family of reward laws on a type with no σ-algebra, both of mean
  `1/2`: for the zero dissimilarity and `c = 1`, `X_ε` is both arms, its packing numbers are `1`,
  and the dimension is `0`.
* Example 3 of the source with `X = [0, 1]`, `f(x) = 1 - x²`, `ℓ(x, y) = (x - y)²` and `c = 1/4`:
  for `0 < ε < 1`, `X_{cε} = [0, ε ^ (1/2) / 2]` contains no open ball of radius `ε`, so the
  packing numbers are `0` for these `ε`, and the dimension is `0`, the source's value.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalityPacking

open Filter Topology Set MeasureTheory ProbabilityTheory unitInterval
open Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.NoisyEvaluations

/-- The formula of the dimension is `0` when the packing numbers are `0` or `1`. -/
theorem max_zero_limsup_of_le_one {N : ℝ → ℕ} (hN : ∀ ε, N ε ≤ 1) :
    max 0 (limsup (fun ε ↦ ((Real.log (N ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0)) = 0 := by
  have h : ∀ ε, Real.log (N ε) = 0 := fun ε ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hN ε) with h | h <;> simp [h]
  simp [h]

/-- If every open ball of radius `ε > 0` contained in `A` is centered in `A` and `A` contains no
such ball, the packing number of `A` is `0`. -/
theorem isPackingNumber_zero {X : Type*} {ℓ : Dissimilarity X} {A : Set X} {ε : ℝ}
    (h : ∀ x, ¬ ℓ.ball x ε ⊆ A) : ℓ.IsPackingNumber A ε 0 :=
  ⟨⟨Fin.elim0, Dissimilarity.isPacking_zero A ε _⟩, fun m ⟨x, hx⟩ ↦ by
    by_contra hm
    exact h (x ⟨0, by omega⟩) (hx.2 _)⟩

/-- On a one-point space, the packing number of the whole space is `1` for every `ε > 0`: a
point gives a packing, and two balls, both the whole space, are not disjoint. -/
theorem isPackingNumber_univ_unit (ℓ : Dissimilarity Unit) {ε : ℝ} (hε : 0 < ε) :
    ℓ.IsPackingNumber univ ε 1 :=
  ⟨⟨fun _ ↦ (), fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk, fun _ ↦ subset_univ _⟩,
    fun _ ⟨_, hx⟩ ↦ by simpa using hx.card_le hε⟩

/-- On a one-point space, the near-optimality dimension is `0`, for every family of measures,
every dissimilarity and every `c ≥ 0`. -/
theorem isPackingNearOptimalityDimension_unit (ν : Unit → Measure I) (ℓ : Dissimilarity Unit)
    {c : ℝ} (hc : 0 ≤ c) : IsPackingNearOptimalityDimension ν ℓ c 0 := by
  have hbest : bestMeanPayoff ν = meanPayoff ν () := by
    simp [bestMeanPayoff]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ 1, fun ε hε ↦ ?_,
    (max_zero_limsup_of_le_one fun _ ↦ le_rfl).symm⟩
  have hset : {x : Unit | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true, hbest]
    have : 0 ≤ c * ε := mul_nonneg hc hε.1.le
    linarith
  rw [hset]
  exact isPackingNumber_univ_unit ℓ hε.1

/-- On a one-point space, the bound of the dimension `0`: for every `d' > 0`, the packing numbers
are at most `ε ^ (-d')` for every small enough `ε > 0`. -/
example (ν : NoisyEvaluations Unit) (ℓ : Dissimilarity Unit) {d' : ℝ} (hd' : 0 < d') :
    ∃ εd ∈ Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ε ≤ εd → ∀ m : ℕ,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - 1 * ε ≤ meanPayoff ν x} ε m →
        (m : ℝ) ≤ ε ^ (-d') :=
  (isPackingNearOptimalityDimension_unit ν ℓ zero_le_one).le_rpow_neg (by exact_mod_cast hd')

/-- For a family of probability measures and `c < 0`, the near-optimality dimension is `0` on
every nonempty set: `X_{cε}` is empty, as `f ≤ f* < f* - cε`, so its packing numbers are `0`. -/
theorem isPackingNearOptimalityDimension_of_neg {X : Type*} [Nonempty X] (ν : X → Measure I)
    [∀ x, IsProbabilityMeasure (ν x)] (ℓ : Dissimilarity X) {c : ℝ} (hc : c < 0) :
    IsPackingNearOptimalityDimension ν ℓ c 0 := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ 0,
    fun ε hε ↦ isPackingNumber_zero fun x hx ↦ ?_,
    (max_zero_limsup_of_le_one fun _ ↦ zero_le_one).symm⟩
  have hball := hx (ℓ.mem_ball_self hε.1)
  have h1 := meanPayoff_le_bestMeanPayoff ν x
  have h2 : 0 < c * ε * -1 := by nlinarith [hε.1]
  simp only [mem_ofPred_eq] at hball
  linarith

/-! ### Example 3 of the source, with `D = 1`, `a = 2` and `c = 1/4` -/

/-- The reward `1 - x²` at `x ∈ [0, 1]`. -/
noncomputable def payoff (x : I) : I :=
  ⟨1 - (x : ℝ) ^ 2, by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩

theorem measurable_payoff : Measurable payoff :=
  (by fun_prop : Continuous fun x : I ↦ 1 - (x : ℝ) ^ 2).measurable.subtype_mk

/-- Noisy evaluations on `[0, 1]` with the deterministic reward `1 - x²`. -/
noncomputable def example3 : NoisyEvaluations I where
  kernel := Kernel.deterministic payoff measurable_payoff
  isMarkovKernel_kernel := inferInstance

theorem meanPayoff_example3 (x : I) : meanPayoff example3 x = 1 - (x : ℝ) ^ 2 := by
  simp [meanPayoff, example3, Kernel.deterministic_apply, payoff]

theorem bestMeanPayoff_example3 : bestMeanPayoff example3 = 1 := by
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · rw [meanPayoff_example3]
    nlinarith [x.2.1]
  · have := meanPayoff_le_bestMeanPayoff example3 0
    rwa [meanPayoff_example3, Icc.coe_zero, sq, mul_zero, sub_zero] at this

/-- The dissimilarity `(x - y)²` on `[0, 1]`. -/
def sqDist : Dissimilarity I where
  toFun x y := ((x : ℝ) - y) ^ 2
  nonneg' _ _ := sq_nonneg _
  apply_self' _ := by simp

/-- In Example 3 with `c = 1/4`, for `0 < ε < 1` no open ball of radius `ε` is contained in
`X_{ε/4} = [0, ε ^ (1/2) / 2]`: the ball centered at `x` contains its center, so
`x ≤ ε ^ (1/2) / 2`, and then it contains `3 ε ^ (1/2) / 4`, outside the set. -/
theorem not_ball_subset_example3 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : I) :
    ¬ sqDist.ball x ε ⊆
      {x | bestMeanPayoff example3 - 1 / 4 * ε ≤ meanPayoff example3 x} := by
  intro hsub
  set r := Real.sqrt ε with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε0
  have hrr : r ^ 2 = ε := Real.sq_sqrt hε0.le
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]
    linarith
  have hmem : ∀ z : I, z ∈ sqDist.ball x ε → (z : ℝ) ^ 2 ≤ ε / 4 := fun z hz ↦ by
    have := hsub hz
    simp only [mem_ofPred_eq, bestMeanPayoff_example3, meanPayoff_example3] at this
    linarith
  -- The center is in the set, so `x ≤ r / 2`.
  have hx : (x : ℝ) ^ 2 ≤ ε / 4 := hmem x (sqDist.mem_ball_self hε0)
  have hx2 : (x : ℝ) ≤ r / 2 := by nlinarith [x.2.1]
  -- The point `3 r / 4` is in the ball, but not in the set.
  set y : I := ⟨3 * r / 4, by positivity, by linarith⟩
  have hy : y ∈ sqDist.ball x ε := by
    change (((x : ℝ) - 3 * r / 4) ^ 2) < ε
    nlinarith [x.2.1]
  have := hmem y hy
  change (3 * r / 4) ^ 2 ≤ ε / 4 at this
  nlinarith

/-- In Example 3 with `c = 1/4`, the packing numbers are `0` for `0 < ε < 1`, and the
near-optimality dimension is `0`, the source's value. -/
example : IsPackingNearOptimalityDimension example3 sqDist (1 / 4) 0 :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ 0,
    fun _ hε ↦ isPackingNumber_zero (not_ball_subset_example3 hε.1 (by linarith [hε.2])),
    (max_zero_limsup_of_le_one fun _ ↦ zero_le_one).symm⟩

/-! ### A family of reward laws on two arms with no σ-algebra -/

/-- If every value of `ℓ` is below `ε`, the packing number of the whole of a nonempty space is
`1`: a point gives a packing, and any two open balls of radius `ε` share every point. -/
theorem isPackingNumber_univ_of_forall_lt {X : Type*} [Nonempty X] {ℓ : Dissimilarity X} {ε : ℝ}
    (h : ∀ x y, ℓ x y < ε) : ℓ.IsPackingNumber univ ε 1 := by
  refine ⟨⟨fun _ ↦ Classical.arbitrary X, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk,
    fun _ ↦ subset_univ _⟩, fun m ⟨x, hx⟩ ↦ ?_⟩
  by_contra hm
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have hd := hx.1 h01
  rw [Function.onFun, Set.disjoint_left] at hd
  exact hd (ℓ.mem_ball.2 (h _ (x ⟨0, by omega⟩))) (ℓ.mem_ball.2 (h _ _))

/-- The zero dissimilarity on two arms. -/
def zeroDissimilarityTwoArms : Dissimilarity TwoArms :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- For the two arms of `twoArmLaws`, both of mean `1/2`, the zero dissimilarity and `c = 1`, the
packing numbers of `X_ε`, both arms, are `1`, and the near-optimality dimension is `0`. -/
example : IsPackingNearOptimalityDimension twoArmLaws zeroDissimilarityTwoArms 1 0 := by
  have hbest : bestMeanPayoff twoArmLaws = 1 / 2 := by
    simp [bestMeanPayoff, meanPayoff_twoArmLaws]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ 1, fun ε hε ↦ ?_,
    (max_zero_limsup_of_le_one fun _ ↦ le_rfl).symm⟩
  have hset : {x | bestMeanPayoff twoArmLaws - 1 * ε ≤ meanPayoff twoArmLaws x} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true, hbest, meanPayoff_twoArmLaws]
    linarith [hε.1]
  rw [hset]
  exact isPackingNumber_univ_of_forall_lt fun _ _ ↦ hε.1

#print axioms IsPackingNearOptimalityDimension.le_rpow_neg

end CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalityPacking
