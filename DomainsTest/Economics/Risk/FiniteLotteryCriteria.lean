/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Risk.FiniteLotteryCriteria
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for finite-lottery risk-aversion and dominance criteria

Exercises for `Domains.Economics.Risk.FiniteLotteryCriteria`, each going from a computation to
the general criterion and then to a separating boundary case.

* Risk aversion: an affine utility meets the Jensen bound with equality. For the fair `0`/`2`
  lottery the expected square of wealth exceeds the square of its mean, so the square is not
  risk averse and hence not concave on `[0, ∞)`. The concave `w ↦ -w ^ 2` satisfies the bound.
  A sure outcome and its zero-mass two-state encoding meet the bound with equality for every
  utility; constant wealth on the fair coin gives equality for the square.
* First-order dominance on the prizes `0 < 1 < 2` (`Fin 3`): the fair endpoints `0`/`2` and the
  sure middle `1` have the same mean but crossing CDFs, so neither dominates the other and two
  threshold utilities rank them in opposite ways; moving the low half of the fair lottery from
  `0` to `1` gives a genuine dominating lottery, strict at the threshold `0`, which every
  monotone utility weakly prefers.
-/

namespace DomainsTest.Economics.Risk.FiniteLotteryCriteria

open Convexity MathlibExt.Economics.ExpectedUtility MathlibExt.Economics.Risk

/-! ### Risk aversion -/

/-- The fair coin on two states. -/
noncomputable def fairCoin : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- The fair `0`/`2` wealth lottery. -/
def endpointWealth : Fin 2 → ℝ := ![0, 2]

theorem mean_endpointWealth : expectedUtility endpointWealth fairCoin = 1 := by
  norm_num [expectedUtility, fairCoin, endpointWealth, Fin.sum_univ_two]

/-- An affine utility: expected utility equals the utility of the mean, here `3 * 1 + 1`. -/
example : expectedUtility ((fun w => 3 * w + 1) ∘ endpointWealth) fairCoin = 4 := by
  rw [expectedUtility_comp_affine, mean_endpointWealth]
  norm_num

example : expectedUtility ((fun w => 3 * w + 1) ∘ endpointWealth) fairCoin =
    (fun w => 3 * w + 1) (expectedUtility endpointWealth fairCoin) :=
  expectedUtility_comp_affine 3 1 fairCoin endpointWealth

/-- Affine utilities are risk averse everywhere, hence concave by the criterion. -/
example : ConcaveOn ℝ Set.univ (fun w : ℝ => 3 * w + 1) :=
  (isRiskAverseOn_iff_concaveOn convex_univ).mp (isRiskAverseOn_affine Set.univ 3 1)

/-- The square of wealth gives the fair `0`/`2` coin expected utility `2`, above the utility
`1` of its sure mean. -/
theorem expectedUtility_sq_endpointWealth :
    expectedUtility ((fun w : ℝ => w ^ 2) ∘ endpointWealth) fairCoin = 2 := by
  norm_num [expectedUtility, fairCoin, endpointWealth, Fin.sum_univ_two]

/-- The square of nonnegative wealth is not risk averse: the two-point fair coin violates the
Jensen bound. -/
public theorem not_isRiskAverseOn_sq : ¬ IsRiskAverseOn (Set.Ici 0) (fun w : ℝ => w ^ 2) := by
  intro h
  have key := h fairCoin endpointWealth (by
    intro i
    fin_cases i <;> norm_num [endpointWealth])
  rw [expectedUtility_sq_endpointWealth, mean_endpointWealth] at key
  norm_num at key

/-- The square is not concave on `[0, ∞)`: concavity would imply weak risk aversion there. -/
example : ¬ ConcaveOn ℝ (Set.Ici 0) (fun w : ℝ => w ^ 2) := fun h =>
  not_isRiskAverseOn_sq ((isRiskAverseOn_iff_concaveOn (convex_Ici 0)).mpr h)

/-- The binary-lottery necessity applied directly: testing only two-state lotteries. -/
example : ¬ ∀ (z : Fin 2 → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1),
    (∀ i, z i ∈ Set.Ici (0 : ℝ)) →
      expectedUtility ((fun w : ℝ => w ^ 2) ∘ z) (StdSimplex.duple 0 1 hs ht hst) ≤
        (fun w : ℝ => w ^ 2) (expectedUtility z (StdSimplex.duple 0 1 hs ht hst)) := by
  intro h
  exact (not_isRiskAverseOn_sq ((isRiskAverseOn_iff_concaveOn (convex_Ici 0)).mpr
    (concaveOn_of_forall_duple (convex_Ici 0) h)))

/-- The concave `w ↦ -w ^ 2` on `[0, ∞)` satisfies the Jensen bound on the fair coin. -/
example : expectedUtility ((fun w : ℝ => -w ^ 2) ∘ endpointWealth) fairCoin ≤
    (fun w : ℝ => -w ^ 2) (expectedUtility endpointWealth fairCoin) := by
  have hc : ConcaveOn ℝ (Set.Ici 0) (fun w : ℝ => -w ^ 2) := by
    exact (convexOn_pow 2).neg
  exact hc.expectedUtility_comp_le fairCoin (by
    intro i
    fin_cases i <;> norm_num [endpointWealth])

example : expectedUtility ((fun w : ℝ => -w ^ 2) ∘ endpointWealth) fairCoin = -2 := by
  norm_num [expectedUtility, fairCoin, endpointWealth, Fin.sum_univ_two]

/-- A sure lottery meets the Jensen bound with equality, even for the square. -/
example : expectedUtility ((fun w : ℝ => w ^ 2) ∘ endpointWealth) (StdSimplex.single 1) =
    (fun w : ℝ => w ^ 2) (expectedUtility endpointWealth (StdSimplex.single 1)) :=
  expectedUtility_comp_single _ endpointWealth 1

/-- The two-state lottery with zero mass on the second state. -/
noncomputable def zeroMass : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num)

/-- Zero mass on a state leaves the sure lottery on the other. -/
theorem zeroMass_eq_single : zeroMass = StdSimplex.single 0 := by
  ext i
  fin_cases i <;> simp [zeroMass]

/-- Zero mass on a state removes all risk, for every utility. -/
example (u : ℝ → ℝ) (z : Fin 2 → ℝ) :
    expectedUtility (u ∘ z) zeroMass = u (expectedUtility z zeroMass) := by
  rw [zeroMass_eq_single]
  exact expectedUtility_comp_single u z 0

/-- Constant wealth meets the Jensen bound with equality for the square, on the fair coin. -/
example : expectedUtility ((fun w : ℝ => w ^ 2) ∘ ![5, 5]) fairCoin =
    (fun w : ℝ => w ^ 2) (expectedUtility ![5, 5] fairCoin) := by
  norm_num [expectedUtility, fairCoin, Fin.sum_univ_two]

/-! ### First-order dominance on the prizes `0 < 1 < 2` -/

/-- The fair lottery on the endpoint prizes `0` and `2`. -/
@[expose] public noncomputable def fairEndpoints : StdSimplex ℝ (Fin 3) :=
  StdSimplex.duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- The sure middle prize `1`. -/
@[expose] public noncomputable def sureMiddle : StdSimplex ℝ (Fin 3) := StdSimplex.single 1

/-- The fair lottery on the prizes `1` and `2`: the low half of `fairEndpoints` moved up. -/
noncomputable def fairUpper : StdSimplex ℝ (Fin 3) :=
  StdSimplex.duple 1 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- The monetary value of a prize. -/
def money (i : Fin 3) : ℝ := (i : ℕ)

theorem monotone_money : Monotone money := fun _ _ h => by
  unfold money
  exact_mod_cast h

/-- The two lotteries have the same mean `1`. -/
example : expectedUtility money fairEndpoints = 1 ∧ expectedUtility money sureMiddle = 1 := by
  constructor
  · norm_num [expectedUtility, fairEndpoints, money, Fin.sum_univ_three]
  · simp [sureMiddle, expectedUtility_single, money]

/-- The CDFs cross: the sure middle lies above the fair endpoints at `1`. -/
public theorem not_firstOrderDominates_sureMiddle_fairEndpoints :
    ¬ FirstOrderDominates sureMiddle fairEndpoints := by
  intro h
  have h1 := h 1
  norm_num [sureMiddle, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three] at h1

/-- The CDFs cross: the fair endpoints lie above the sure middle at `0`. -/
public theorem not_firstOrderDominates_fairEndpoints_sureMiddle :
    ¬ FirstOrderDominates fairEndpoints sureMiddle := by
  intro h
  have h0 := h 0
  norm_num [sureMiddle, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three] at h0

/-- A threshold utility at `0` strictly prefers the sure middle. -/
example : expectedUtility (thresholdUtility 0) fairEndpoints <
    expectedUtility (thresholdUtility 0) sureMiddle := by
  rw [expectedUtility_thresholdUtility, expectedUtility_thresholdUtility]
  norm_num [sureMiddle, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three]

/-- A threshold utility at `1` strictly prefers the fair endpoints. -/
example : expectedUtility (thresholdUtility 1) sureMiddle <
    expectedUtility (thresholdUtility 1) fairEndpoints := by
  rw [expectedUtility_thresholdUtility, expectedUtility_thresholdUtility]
  norm_num [sureMiddle, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three]

/-- By the criterion, some monotone utility strictly prefers each lottery of the crossing pair. -/
example : ¬ ∀ u : Fin 3 → ℝ, Monotone u →
    expectedUtility u fairEndpoints ≤ expectedUtility u sureMiddle :=
  fun h => not_firstOrderDominates_sureMiddle_fairEndpoints
    (firstOrderDominates_iff_forall_monotone.mpr h)

example : ¬ ∀ u : Fin 3 → ℝ, Monotone u →
    expectedUtility u sureMiddle ≤ expectedUtility u fairEndpoints :=
  fun h => not_firstOrderDominates_fairEndpoints_sureMiddle
    (firstOrderDominates_iff_forall_monotone.mpr h)

/-- A genuine dominating pair: `fairUpper` first-order dominates `fairEndpoints`. -/
theorem firstOrderDominates_fairUpper_fairEndpoints :
    FirstOrderDominates fairUpper fairEndpoints := by
  intro t
  fin_cases t <;>
    norm_num [fairUpper, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three]

/-- The separation is strict at the threshold `0`. -/
example : ∑ x ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), fairUpper.weights x <
    ∑ x ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), fairEndpoints.weights x := by
  norm_num [fairUpper, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three]

/-- The dominance is not reversed. -/
example : ¬ FirstOrderDominates fairEndpoints fairUpper := by
  intro h
  have h0 := h 0
  norm_num [fairUpper, fairEndpoints, Finset.sum_filter, Fin.sum_univ_three] at h0

/-- Every monotone utility weakly prefers the dominating lottery. -/
example (u : Fin 3 → ℝ) (hu : Monotone u) :
    expectedUtility u fairEndpoints ≤ expectedUtility u fairUpper :=
  firstOrderDominates_iff_forall_monotone.mp firstOrderDominates_fairUpper_fairEndpoints u hu

/-- With money as utility the mean rises strictly, from `1` to `3 / 2`. -/
example : expectedUtility money fairEndpoints = 1 ∧ expectedUtility money fairUpper = 3 / 2 := by
  constructor <;> norm_num [expectedUtility, fairEndpoints, fairUpper, money, Fin.sum_univ_three]

end DomainsTest.Economics.Risk.FiniteLotteryCriteria
