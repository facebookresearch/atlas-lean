/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Zeroth-order subcritical quasi-stationary law as an exponential mixture

In the setting of `quasiStationaryLaplace_firstOrder` (Burden and Griffiths 2023, Theorem 1),
with Malthusian growth parameter `α = -1/2`, the leading term of the expansion of the
quasi-stationary Laplace transform `ζ(φ)` as `θ → 0`,

`ζ₀(φ) = ∑ i, π i / (1 + φ i)`,

is the Laplace transform of the mixture, with weights `π i`, of the exponential laws of mean `1`
on the coordinate axes (their Remark 1, Section 5).

## Main statements

* `quasiStationaryLaplace_zerothOrder`: the Laplace transform of `zerothOrderMixture π` is
  `∑ i, π i / (1 + φ i)`.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3: Section 5, Remark 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace WantedExt.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrderWanted

open MathlibExt.Probability.MultitypeFellerDiffusion

/-- The mixture, with weights `π i`, of the exponential laws of mean `1` on the coordinate axes:
the `i`-th component is the pushforward of `expMeasure 1` along `y ↦ Pi.single i y`, weighted by
`π i`. In the source this is the law whose Laplace transform is the leading term `ζ₀`. -/
noncomputable def zerothOrderMixture {d : ℕ} (π : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  ∑ i, ENNReal.ofReal (π i) • (expMeasure 1).map (Pi.single i)

/-- **Zeroth-order subcritical quasi-stationary law as an exponential mixture** (Burden and
Griffiths 2023, Remark 1 of Section 5, numbered as in arXiv:2107.13197v3). In the setting of
`quasiStationaryLaplace_firstOrder` with `α = -1/2`, let `π` be probability weights (`π i ≥ 0`,
`∑ i, π i = 1`; in the source, the stationary distribution of the irreducible stochastic matrix
`P`) and `φ` with `φ i > 0` for all `i`. Then the Laplace transform at `φ` of the mixture
`zerothOrderMixture π` is the leading term `ζ₀(φ) = ∑ i, π i / (1 + φ i)`.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Remark 1 (Section 5). -/
theorem_wanted quasiStationaryLaplace_zerothOrder {d : ℕ} (π : Fin d → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) :
    ∫ x, laplaceTest φ x ∂(zerothOrderMixture π) = ∑ i, π i / (1 + φ i)

end WantedExt.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrderWanted
