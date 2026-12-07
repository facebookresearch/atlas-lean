/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import MathlibExt.InformationTheory.HockeyStickDivergence
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Total variation norm of discrete laws

For probability mass functions `p` and `q` on a measurable space in which singletons are
measurable, Mathlib's total variation distance `tvDist p.toMeasure q.toMeasure`, the total
variation norm `‖p - q‖` with values in `[0, 2]`, is the `ℓ¹` distance
`∑' x, |p(x) - q(x)|` of the masses, a sum of a summable family.

## Main results

* `tvDist_toMeasure_eq_tsum_abs_sub`: the family `fun x => |p(x) - q(x)|` is summable and
  `tvDist p.toMeasure q.toMeasure = ∑' x, |p(x) - q(x)|`.

The proof reuses two identities: `tvDist μ ν = 2 * totalVariationDist μ ν` for probability
measures (`MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`), where
`totalVariationDist μ ν = sup_B |μ(B) - ν(B)|`, and, for probability mass functions,
`totalVariationDist p.toMeasure q.toMeasure = ∑' x, max (p(x) - q(x)) 0`
(`HockeyStickDivergence.hockeyStick_one` and `HockeyStickDivergence.hockeyStick_eq_tsum`).
As both families of masses sum to `1`, the sum of the positive parts is half the sum of the
absolute values.

## References

D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, Proposition 4.2, for probability distributions on a finite set.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.TotalVariationDistance

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Total variation norm of discrete laws is the l1 distance of their masses.** Let $X$ be a
measurable space in which singletons are measurable, and let $p$ and $q$ be probability mass
functions on $X$, with induced probability measures $\mu_p$ and $\mu_q$. Then the family
$(\lvert p(x) - q(x) \rvert)_{x \in X}$ is summable, and the total variation norm
$\lVert \mu_p - \mu_q \rVert_{TV}$ (Mathlib's `tvDist`, the total variation of the signed measure
$\mu_p - \mu_q$, which takes values in $[0, 2]$) is its sum:

$$
\lVert \mu_p - \mu_q \rVert_{TV} = \sum_{x \in X} \lvert p(x) - q(x) \rvert .
$$

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, Proposition 4.2, for probability distributions on a finite set, with the total
variation distance $\max_A \lvert \mu(A) - \nu(A) \rvert$, half the norm here. -/
theorem tvDist_toMeasure_eq_tsum_abs_sub (p q : PMF X) :
    Summable (fun x => |(p x).toReal - (q x).toReal|) ∧
      tvDist p.toMeasure q.toMeasure = ∑' x, |(p x).toReal - (q x).toReal| := by
  have hp : Summable fun x => (p x).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hq : Summable fun x => (q x).toReal :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  have hp1 : ∑' x, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun x => p.apply_ne_top x, p.tsum_coe, ENNReal.toReal_one]
  have hq1 : ∑' x, (q x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun x => q.apply_ne_top x, q.tsum_coe, ENNReal.toReal_one]
  have hmax : Summable fun x => max ((p x).toReal - (q x).toReal) 0 :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun x => max_le (by linarith [ENNReal.toReal_nonneg (a := q x)]) ENNReal.toReal_nonneg) hp
  have habs : ∀ x, |(p x).toReal - (q x).toReal| =
      2 * max ((p x).toReal - (q x).toReal) 0 - ((p x).toReal - (q x).toReal) := by
    intro x
    rcases le_total 0 ((p x).toReal - (q x).toReal) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  refine ⟨(funext habs ▸ (hmax.mul_left 2).sub (hp.sub hq) :), ?_⟩
  rw [InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
    ← InformationTheory.HockeyStickDivergence.hockeyStick_one,
    InformationTheory.HockeyStickDivergence.hockeyStick_eq_tsum, tsum_congr habs,
    (hmax.mul_left 2).tsum_sub (hp.sub hq), tsum_mul_left, hp.tsum_sub hq, hp1, hq1]
  simp

end MathlibExt.Probability.TotalVariationDistance
