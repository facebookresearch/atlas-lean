/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# Delta variance of a contrast of log binomial proportions

Linearizing `∑ i, a i * log (X i / n i)` at the success probabilities gives a
coefficient `a i / (n i * p i)` on the count `X i`. Centering the linearization
only changes it by a constant. Independence lets its variance be computed exactly;
this is not an exact formula for the variance of the nonlinear statistic.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval

namespace ProbabilityTheory

/-- For independent real-valued binomial counts `X i` with sample sizes `n i > 0` and
success probabilities `0 < p i ≤ 1`, the variance of the linear term of the log contrast
with real coefficients `a i` is `∑ i, a i ^ 2 * (1 - p i) / (n i * p i)`.
The finite index type may be empty. The summands are written without centering since
subtracting their means leaves the variance unchanged.

Sources: McGurk et al., *American Journal of Human Genetics* 110 (2023),
supplemental methods §4.6, Eq. S9, <https://doi.org/10.1016/j.ajhg.2023.08.003>.
The finite weighted contrast is derived here. -/
theorem variance_binomial_log_contrast_linearization {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    {n : ι → ℕ} {p : ι → I} (a : ι → ℝ) (hn : ∀ i, 0 < n i)
    (hp : ∀ i, 0 < (p i : ℝ)) (hlaw : ∀ i, HasLaw (X i) Bin(ℝ, n i, p i) P)
    (hind : iIndepFun X P) :
    Var[∑ i, fun ω ↦ (a i / (n i * (p i : ℝ))) * X i ω; P] =
      ∑ i, a i ^ 2 * (1 - (p i : ℝ)) / (n i * (p i : ℝ)) := by
  let c := fun i ↦ a i / (n i * (p i : ℝ))
  have hmem (i : ι) : MemLp (X i) 2 P := (hlaw i).memLp <|
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (by simpa using integrable_map_cast_binomial (n := n i) (p := p i) (fun x : ℝ ↦ x ^ 2))
  have hind' := hind.comp (fun i (x : ℝ) ↦ c i * x) (fun i ↦ measurable_const.mul measurable_id)
  rw [IndepFun.variance_sum (fun i _ ↦ (hmem i).const_mul (c i))
    (fun _ _ _ _ hij ↦ hind'.indepFun hij)]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_const_mul, variance_of_hasLaw_binomial (hlaw i)]
  have hn' : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  dsimp only [c]
  field_simp [hn', (hp i).ne'] <;> ring

end ProbabilityTheory
