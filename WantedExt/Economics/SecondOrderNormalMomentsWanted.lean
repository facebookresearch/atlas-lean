/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.SecondOrderNormalMoments

@[expose] public noncomputable def shockLaw {n : ℕ} (mu : Fin n → ℝ) (v : Fin n → NNReal) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun i ↦ gaussianReal (mu i) (v i))

@[expose] public noncomputable def secondOrderApprox {n : ℕ} (y0 : ℝ) (g : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (mu : Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  y0 + ∑ i, g i * (a i - mu i)
    + 1 / 2 * ∑ i, ∑ j, H i j * (a i - mu i) * (a j - mu j)

/-- Mean and variance of the second-order Taylor approximation under independent
normal shocks. For a center `mu`, nonnegative variances `v`, level `y0 = Y mu`,
gradient entries `g` and symmetric Hessian entries `H` of a function twice
differentiable at `mu`, let `shockLaw mu v` be the product law of independent
`N (mu i) (v i)` components and `secondOrderApprox y0 g H mu` the map
`Y* a = y0 + ∑ i, g i * (a i - mu i)
+ 1 / 2 * ∑ i, ∑ j, H i j * (a i - mu i) * (a j - mu j)`.
Then `E Y* = y0 + 1 / 2 * ∑ i, H i i * v i` and
`Var Y* = ∑ i, (g i) ^ 2 * v i
+ 1 / 2 * ∑ i, ∑ j, (H i j) ^ 2 * v i * v j`.
The symmetry of `H` is the source's consequence of twice differentiability.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic
shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019,
https://doi.org/10.3982/ECTA15202: Appendix D (macro moment approximations),
mean and variance of the second-order approximation. Locators are to NBER
Working Paper 23145, revised September 2018, pp. 69–71. -/
public theorem_wanted secondOrderApprox_mean_variance {n : ℕ}
    (mu : Fin n → ℝ) (v : Fin n → NNReal)
    (y0 : ℝ) (g : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) :
    (∫ a, secondOrderApprox y0 g H mu a ∂shockLaw mu v)
      = y0 + 1 / 2 * ∑ i, H i i * (v i : ℝ) ∧
    variance (secondOrderApprox y0 g H mu) (shockLaw mu v)
      = ∑ i, (g i) ^ 2 * (v i : ℝ)
        + 1 / 2 * ∑ i, ∑ j, (H i j) ^ 2 * (v i : ℝ) * (v j : ℝ)

end WantedExt.Economics.SecondOrderNormalMoments
