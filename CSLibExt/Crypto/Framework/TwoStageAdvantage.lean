/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import MathlibExt.Probability.TotalVariationDistance
import CSLibExt.Crypto.Framework.Averaging
import Mathlib.Analysis.Normed.Group.InfiniteSum
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Averaging bounds for two-stage games

For probability mass functions on an arbitrary first-stage type and Boolean continuations,
`advantage_bind_le` bounds the advantage under a common first-stage law by the expected conditional
advantage. It also bounds the advantage under two different laws by their total variation distance
plus the same expectation under the **second** law, provided singletons of the first-stage type are
measurable. The proof inserts a hybrid that changes only the first-stage law, then changes the
continuation. In the first step, the event where one law has larger point masses bounds the
signed change in win probability. This event is measurable because it is contained in a countable
support.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (January
  2023), Theorems 3.10 and 3.11 (maximizing event and averaging for randomized distinguishers).
* Victor Shoup, *Sequences of Games: A Tool for Taming Complexity in Security Proofs*, IACR
  Cryptology ePrint Archive, Report 2004/332, §1.1, “Transitions based on indistinguishability”
  (author's January 18, 2006 revision).
* Lean API: `CSLibExt.Crypto.Framework.Advantage` (`advantage_eq_dist`, `toReal_apply_false`)
  and `CSLibExt.Crypto.Framework.Averaging` (`winProb_bind`).
-/

public section

namespace Cslib.Crypto.Framework

open MeasureTheory MathlibExt.Probability.TotalVariationDistance
open scoped Cslib.Probability.PMF

private theorem advantage_eq_abs_sub_winProb (p q : PMF Bool) :
    advantage p q = |winProb p - winProb q| := by
  have h (r : PMF Bool) : (r true).toReal = winProb r := by
    have hsum := congrArg ENNReal.toReal (apply_true_add_apply_false r)
    rw [ENNReal.toReal_add (r.apply_ne_top _) (r.apply_ne_top _), ENNReal.toReal_one,
      toReal_apply_false] at hsum
    linarith
  rw [advantage_eq_dist, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, h p, h q,
    toReal_apply_false, toReal_apply_false,
    show 1 - winProb p - (1 - winProb q) = winProb q - winProb p by ring,
    abs_sub_comm (winProb q) (winProb p)]
  ring

private theorem summable_mul_mass {S : Type*} (μ : PMF S) {f : S → ℝ}
    (h₀ : ∀ s, 0 ≤ f s) (h₁ : ∀ s, f s ≤ 1) :
    Summable (fun s => (μ s).toReal * f s) :=
  (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
    (fun s => mul_nonneg ENNReal.toReal_nonneg (h₀ s))
    (fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (h₁ s))

private theorem winProb_bind_sub_le_totalVariationDist {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ ν : PMF S) (F : S → PMF Bool) :
    winProb (μ.bind F) - winProb (ν.bind F) ≤ totalVariationDist μ.toMeasure ν.toMeasure := by
  classical
  let A : Set S := {s | (ν s).toReal < (μ s).toReal}
  have hA : MeasurableSet A := (μ.support_countable.mono fun s (hs : s ∈ A) =>
    (μ.mem_support_iff s).mpr fun hzero => by
      change (ν s).toReal < (μ s).toReal at hs
      rw [hzero, ENNReal.toReal_zero] at hs
      exact (not_lt_of_ge ENNReal.toReal_nonneg) hs).measurableSet
  have hweighted (p : PMF S) := summable_mul_mass p
    (fun s => winProb_nonneg (F s)) (fun s => winProb_le_one (F s))
  have hmass (p : PMF S) : p.toMeasure.real A = ∑' s, A.indicator (fun x => (p x).toReal) s := by
    rw [measureReal_def, p.toMeasure_apply hA, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun s => by by_cases hs : s ∈ A <;> simp [hs]
    · intro s
      by_cases hs : s ∈ A <;> simp [hs, p.apply_ne_top]
  have hsum (p : PMF S) : Summable (A.indicator (fun s => (p s).toReal)) :=
    (ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)).indicator A
  rw [winProb_bind, winProb_bind, ← (hweighted μ).tsum_sub (hweighted ν)]
  refine ((hweighted μ).sub (hweighted ν)).tsum_le_tsum (g := fun s =>
    A.indicator (fun x => (μ x).toReal) s - A.indicator (fun x => (ν x).toReal) s)
    ?_ ((hsum μ).sub (hsum ν)) |>.trans ?_
  · intro s
    rw [← sub_mul]
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (le_of_lt hs)) (winProb_le_one _)
    · simp only [Set.indicator_of_notMem hs, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hs)) (winProb_nonneg _)
  · rw [(hsum μ).tsum_sub (hsum ν), ← hmass μ, ← hmass ν]
    exact (le_abs_self _).trans
      (MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist hA)

/-- **Averaging bound for games with a common first stage.** Let `μ₁` be a probability mass
function on any type `S`, and let `G₀` and `G₁` be Boolean games for each `s : S`, with `true`
counted as a win. When both games draw `s` from `μ₁` before running their continuations, their
absolute difference in win probabilities is at most the expectation under `μ₁` of the conditional
absolute differences. When the first game instead draws from `μ₀`, and singletons of `S` are
measurable, add the total variation distance between the probability measures of `μ₀` and `μ₁`
(the supremum of absolute differences of event probabilities). The expectation still uses `μ₁`;
it is an unordered sum of real masses times conditional advantages, with zero-mass terms zero.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
Theorems 3.10–3.11 (finite-domain statistical-distance and averaging arguments), and Victor Shoup,
*Sequences of Games: A Tool for Taming Complexity in Security Proofs*, §1.1, “Transitions based on
indistinguishability” (the hybrid step). -/
theorem advantage_bind_le {S : Type*} (μ₁ : PMF S) (G₀ G₁ : S → PMF Bool) :
    (advantage (μ₁.bind G₀) (μ₁.bind G₁) ≤ ∑' s, (μ₁ s).toReal * advantage (G₀ s) (G₁ s)) ∧
    ∀ [MeasurableSpace S] [MeasurableSingletonClass S] (μ₀ : PMF S),
      advantage (μ₀.bind G₀) (μ₁.bind G₁) ≤ totalVariationDist μ₀.toMeasure μ₁.toMeasure +
        ∑' s, (μ₁ s).toReal * advantage (G₀ s) (G₁ s) := by
  have hcommon : advantage (μ₁.bind G₀) (μ₁.bind G₁) ≤
      ∑' s, (μ₁ s).toReal * advantage (G₀ s) (G₁ s) := by
    have h (G : S → PMF Bool) := summable_mul_mass μ₁
      (fun s => winProb_nonneg (G s)) (fun s => winProb_le_one (G s))
    simp only [advantage_eq_abs_sub_winProb, winProb_bind]
    rw [← (h G₀).tsum_sub (h G₁)]
    simpa only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      (norm_tsum_le_tsum_norm ((h G₀).sub (h G₁)).norm)
  refine ⟨hcommon, ?_⟩
  intro _ _ μ₀
  refine (advantage_triangle _ (μ₁.bind G₀) _).trans (add_le_add ?_ hcommon)
  rw [advantage_eq_abs_sub_winProb, abs_sub_le_iff]
  refine ⟨winProb_bind_sub_le_totalVariationDist μ₀ μ₁ G₀, ?_⟩
  rw [totalVariationDist_comm]
  exact winProb_bind_sub_le_totalVariationDist μ₁ μ₀ G₀

end Cslib.Crypto.Framework
