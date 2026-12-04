/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Risk.FirstOrderDominance
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite-lottery criteria for risk aversion and first-order dominance

Lotteries are points of `Convexity.StdSimplex ℝ X` over a finite type `X`, and expectations are
the `expectedUtility` of `Domains.Economics.ExpectedUtility.VonNeumannMorgenstern`. A finite
monetary lottery pays the wealth `z x` in state `x`, so its mean wealth is `expectedUtility z p`
and its expected utility under a Bernoulli utility `u : ℝ → ℝ` is `expectedUtility (u ∘ z) p`.

*Risk aversion.* A Bernoulli utility `u` is risk averse on a set `S` of wealth levels
(`IsRiskAverseOn`) when every finite lottery with wealth in `S` is weakly worse than its mean
received for sure. On a convex `S` this holds exactly when `u` is concave on `S`: concavity gives
it by the finite Jensen inequality (`ConcaveOn.le_map_sum`), and conversely the binary lotteries
(`StdSimplex.duple`) alone already force concavity. No differentiability, continuity or
monotonicity of `u` is assumed; the convexity of `S` is an explicit hypothesis, and it is what
puts the mean wealth back in `S` (`expectedUtility_mem_of_convex`).

*First-order dominance.* On a finite linearly ordered prize set, the CDF dominance
`FirstOrderDominates q p` of `Domains.Economics.Risk.FirstOrderDominance` holds exactly when
every monotone real Bernoulli utility weakly prefers `q` to `p`. The forward direction is the
Atlas theorem `expectedUtility_le_of_firstOrderDominates`; the converse tests the threshold
utilities `thresholdUtility t`, the indicators of the prizes above `t`, whose expected utility is
one minus the CDF at `t`.

## Main definitions

* `IsRiskAverseOn S u`: every finite lottery with wealth in `S` is weakly worse than its mean.
* `thresholdUtility t`: the monotone `0`/`1` utility of the prizes strictly above `t`.

## Main results

* `expectedUtility_mem_of_convex`: the mean wealth stays in a convex set of wealth levels.
* `ConcaveOn.expectedUtility_comp_le`: finite Jensen for wealth lotteries.
* `concaveOn_of_forall_duple`: binary lotteries with wealth in a convex `S` force concavity.
* `isRiskAverseOn_iff_concaveOn`: on a convex set, risk aversion is concavity.
* `expectedUtility_comp_affine`, `isRiskAverseOn_affine`: affine utilities are risk neutral.
* `expectedUtility_comp_single`: a sure lottery meets the Jensen bound with equality.
* `expectedUtility_thresholdUtility`: the expected threshold utility is one minus the CDF.
* `firstOrderDominates_iff_forall_monotone`: CDF dominance holds iff every monotone utility
  ranks the expectations accordingly.

## References

* D. Oyama, *Microeconomics I, 5. Choice under Uncertainty*, lecture slides (May 22, 2025):
  slides 15--17 (risk aversion and Jensen's inequality), Definition 5.3 and Proposition 5.2
  (first-order stochastic dominance), here specialized to finitely many prizes.
* J. Hadar and W. R. Russell, "Rules for ordering uncertain prospects", American Economic Review
  59 (1969), 25--34.
-/

namespace MathlibExt.Economics.Risk

open Convexity MathlibExt.Economics.ExpectedUtility

/-! ### Risk aversion and concavity -/

/-- The Bernoulli utility `u` is **risk averse** on the set `S` of wealth levels: for every finite
lottery `p` whose wealth `z x` lies in `S` in every state, the expected utility
`E_p[u ∘ z]` is at most the utility `u (E_p[z])` of the mean wealth received for sure
(Oyama, slide 16). -/
def IsRiskAverseOn (S : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ ⦃X : Type⦄ [Fintype X] (p : StdSimplex ℝ X) (z : X → ℝ), (∀ x, z x ∈ S) →
    expectedUtility (u ∘ z) p ≤ u (expectedUtility z p)

/-- The mean wealth of a finite lottery with wealth in a convex set `S` lies in `S`. -/
theorem expectedUtility_mem_of_convex {X : Type*} [Fintype X] {S : Set ℝ} (hS : Convex ℝ S)
    (p : StdSimplex ℝ X) {z : X → ℝ} (hz : ∀ x, z x ∈ S) : expectedUtility z p ∈ S := by
  have h := hS.sum_mem (t := Finset.univ) (w := fun x => p.weights x) (z := z)
    (fun x _ => p.weights_nonneg x) p.total_of_fintype (fun x _ => hz x)
  simpa [expectedUtility, smul_eq_mul] using h

/-- **Finite Jensen inequality for wealth lotteries** (Oyama's weak criterion, slide 16).
A utility concave on `S` gives every finite lottery with wealth in `S` at most the utility
of its mean. -/
theorem ConcaveOn.expectedUtility_comp_le {X : Type*} [Fintype X] {S : Set ℝ} {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ S u) (p : StdSimplex ℝ X) {z : X → ℝ} (hz : ∀ x, z x ∈ S) :
    expectedUtility (u ∘ z) p ≤ u (expectedUtility z p) := by
  have h := hu.le_map_sum (t := Finset.univ) (w := fun x => p.weights x)
    (fun x _ => p.weights_nonneg x) p.total_of_fintype (fun x _ => hz x)
  simpa [expectedUtility, smul_eq_mul] using h

/-- A concave utility on `S` is risk averse on `S`. -/
theorem ConcaveOn.isRiskAverseOn {S : Set ℝ} {u : ℝ → ℝ} (hu : ConcaveOn ℝ S u) :
    IsRiskAverseOn S u :=
  fun _ _ p _ hz => ConcaveOn.expectedUtility_comp_le hu p hz

/-- **Binary lotteries force concavity.** On a convex set `S`, if every lottery on two states
(paying `z 0` with probability `s` and `z 1` with probability `t = 1 - s`, wealth in `S`) is
weakly worse than its mean, then `u` is concave on `S`. -/
theorem concaveOn_of_forall_duple {S : Set ℝ} {u : ℝ → ℝ} (hS : Convex ℝ S)
    (h : ∀ (z : Fin 2 → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1),
      (∀ i, z i ∈ S) →
        expectedUtility (u ∘ z) (StdSimplex.duple 0 1 hs ht hst) ≤
          u (expectedUtility z (StdSimplex.duple 0 1 hs ht hst))) :
    ConcaveOn ℝ S u := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : ∀ i, (![x, y] : Fin 2 → ℝ) i ∈ S := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have key := h ![x, y] a b ha hb hab hz
  simpa [expectedUtility, Fin.sum_univ_two, smul_eq_mul] using key

/-- **Risk aversion is concavity** (Oyama, slides 15--17, finite lotteries): on a convex set `S`
of wealth levels, `u` is risk averse on `S` if and only if `u` is concave on `S`. -/
theorem isRiskAverseOn_iff_concaveOn {S : Set ℝ} {u : ℝ → ℝ} (hS : Convex ℝ S) :
    IsRiskAverseOn S u ↔ ConcaveOn ℝ S u :=
  ⟨fun h => concaveOn_of_forall_duple hS fun z _ _ hs ht hst hz =>
      h (StdSimplex.duple 0 1 hs ht hst) z hz,
    ConcaveOn.isRiskAverseOn⟩

/-- An affine utility `w ↦ a * w + b` has expected utility equal to the utility of the mean
wealth, for every finite lottery. -/
theorem expectedUtility_comp_affine {X : Type*} [Fintype X] (a b : ℝ) (p : StdSimplex ℝ X)
    (z : X → ℝ) :
    expectedUtility ((fun w => a * w + b) ∘ z) p = a * expectedUtility z p + b := by
  unfold expectedUtility
  simp only [Function.comp_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    p.total_of_fintype, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- An affine utility is risk averse on every set of wealth levels (with equality in the Jensen
bound, so it is also risk loving). -/
theorem isRiskAverseOn_affine (S : Set ℝ) (a b : ℝ) : IsRiskAverseOn S (fun w => a * w + b) :=
  fun _ _ p z _ => (expectedUtility_comp_affine a b p z).le

/-- A sure lottery meets the Jensen bound with equality, for every utility: a degenerate lottery
cannot witness a strict preference for the sure mean. -/
theorem expectedUtility_comp_single {X : Type*} [Fintype X] (u : ℝ → ℝ) (z : X → ℝ) (x : X) :
    expectedUtility (u ∘ z) (StdSimplex.single x) =
      u (expectedUtility z (StdSimplex.single x)) := by
  rw [expectedUtility_single, expectedUtility_single, Function.comp_apply]

/-! ### First-order dominance and monotone utilities -/

/-- The **threshold utility** at `t`: utility `1` for the prizes strictly above `t` and `0`
otherwise. It is monotone, and its expected utility is one minus the CDF at `t`. -/
def thresholdUtility {α : Type*} [LinearOrder α] (t : α) (x : α) : ℝ :=
  if t < x then 1 else 0

/-- Threshold utilities are monotone. -/
theorem monotone_thresholdUtility {α : Type*} [LinearOrder α] (t : α) :
    Monotone (thresholdUtility t) := by
  intro x y hxy
  unfold thresholdUtility
  by_cases hx : t < x
  · simp [hx, lt_of_lt_of_le hx hxy]
  · simp only [hx, ↓reduceIte]
    split_ifs <;> norm_num

/-- The expected threshold utility at `t` is one minus the CDF at `t`. -/
theorem expectedUtility_thresholdUtility {α : Type*} [Fintype α] [LinearOrder α] (t : α)
    (p : StdSimplex ℝ α) :
    expectedUtility (thresholdUtility t) p =
      1 - ∑ x ∈ Finset.univ.filter (· ≤ t), p.weights x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ t) p.weights
  rw [p.total_of_fintype] at hsplit
  have hgt : expectedUtility (thresholdUtility t) p =
      ∑ x ∈ Finset.univ.filter (fun x => ¬ x ≤ t), p.weights x := by
    unfold expectedUtility thresholdUtility
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : t < x
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  rw [hgt]
  linarith

/-- **Threshold utilities detect dominance.** If every monotone utility weakly prefers `q` to
`p`, then `q` first-order dominates `p`; only the threshold utilities are used. -/
theorem firstOrderDominates_of_forall_monotone {α : Type*} [Fintype α] [LinearOrder α]
    {q p : StdSimplex ℝ α}
    (h : ∀ u : α → ℝ, Monotone u → expectedUtility u p ≤ expectedUtility u q) :
    FirstOrderDominates q p := by
  intro t
  have ht := h (thresholdUtility t) (monotone_thresholdUtility t)
  rw [expectedUtility_thresholdUtility, expectedUtility_thresholdUtility] at ht
  linarith

/-- **First-order dominance is unanimity of monotone utilities** (Oyama, Definition 5.3 and
Proposition 5.2, finitely many prizes): on a finite linearly ordered prize set, `q` first-order
dominates `p` if and only if `E_p[u] ≤ E_q[u]` for every monotone real Bernoulli utility `u`. -/
theorem firstOrderDominates_iff_forall_monotone {α : Type*} [Fintype α] [LinearOrder α]
    {q p : StdSimplex ℝ α} :
    FirstOrderDominates q p ↔
      ∀ u : α → ℝ, Monotone u → expectedUtility u p ≤ expectedUtility u q :=
  ⟨fun h _ hu => expectedUtility_le_of_firstOrderDominates h hu,
    firstOrderDominates_of_forall_monotone⟩

end MathlibExt.Economics.Risk
