/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.Leslie
public import MathlibExt.Dynamics.Ergodic.FurstenbergKesten
public import WantedExt.Biology.SmallNoiseStochasticGrowthWanted
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

/-!
# The exact stochastic growth rate behind the variance penalty

The page "Small-noise stochastic growth rate and the variance penalty on
vital rates" is a compound page. Its small-noise clauses — Tuljapurkar's
expression, the single-entry form with the eigenvalue sensitivity
`ν̃ᵢ ω̃ⱼ / (ν̃ᵀ ω̃)`, and the strict decrease of the expression in the variance
of a vital rate at fixed mean — are already stated in
`WantedExt.Biology.SmallNoiseStochasticGrowthWanted`
(`covarianceTensor`, `approximateGrowthRate`, `singleEntryApproximation` and
`small_noise_growth_variance_penalty`) from the same source, and are not
repeated here.

What is missing is the exact rate the page contrasts them with: the
stochastic growth rate `a = lim (1/m) log |Aₘ ⋯ A₁ ζ|` itself, and the
page's warning that it is not a function of the mean and the variance of the
fluctuating vital rate. The page's example is a fertility of standard
deviation `1`, concentrated near a value slightly below its mean with a rare
large value, beating the two-point fertility of standard deviation `1/2` with
the same mean — the reverse of what the small-noise expression gives. The
comparison with the two-point fertility of the same mean *and the same
standard deviation* is added here, since that is what rules out a dependence
on the mean and the variance alone.

`stochasticGrowthRate` is that limit, along the orbit of a measure-preserving
transformation, with the product taken in the source's order through
`WantedExt.Biology.Ecology.FurstenbergKestenWanted.orbitProduct`
(`X(Tᵐ⁻¹ω) ⋯ X(ω)`); `limUnder` takes an unspecified value where the limit
does not exist. The environments of the statement are serially independent,
as the page's small-noise clauses assume: the coordinate process of an
infinite product measure under the shift.

Sources: Michael Holton Price and James Holland Jones, "Fitness-maximizers
employ pessimistic probability weighting for decisions under risk",
Evolutionary Human Sciences 2 (2020), e28,
https://doi.org/10.1017/ehs.2020.28, Section 5 with Equations (6) to (13) and
Table 1; and Shripad Tuljapurkar, "Population dynamics in variable
environments. III. Evolutionary dynamics of r-selection", Theoretical
Population Biology 21 (1982), 141-165,
https://doi.org/10.1016/0040-5809(82)90010-7, for the original small-noise
approximation.
-/

namespace WantedExt.Biology.PopulationDynamics.SmallNoiseGrowthWanted

open Filter Topology MeasureTheory Matrix MathlibExt.Biology.Ecology.Leslie
open WantedExt.Biology.Ecology.FurstenbergKestenWanted (orbitProduct)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The **stochastic growth rate** of a random product of nonnegative
matrices along the initial age vector `ζ`: the limit of `(1/m)` times the
logarithm of the total size `∑ᵢ (X(Tᵐ⁻¹ω) ⋯ X(ω) ζ)ᵢ` of the projected
population, which for the nonnegative vectors of the page is its
`|Aₘ ⋯ A₁ ζ|`. The matrices are multiplied in the source's order through
`orbitProduct`, and `limUnder` takes an unspecified value at an `ω` where the
limit does not exist. -/
noncomputable def stochasticGrowthRate (T : Ω → Ω)
    (X : Ω → Matrix (Fin d) (Fin d) ℝ) (ζ : Fin d → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun m : ℕ =>
    (m : ℝ)⁻¹ * Real.log (∑ i, (orbitProduct T X m ω *ᵥ ζ) i)

/-- The two-class Leslie matrix of the page's example, with fertilities
`(F, 1/2)` and survival `1/2`. -/
noncomputable def exampleLeslie (F : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  leslieMatrix (fun j => if j = 0 then F else 1 / 2) (fun _ => 1 / 2)

/-- The shift on environment sequences. -/
def shift (ω : ℕ → ℝ) : ℕ → ℝ := fun k => ω (k + 1)

/-- **The exact growth rate is not a function of the mean and the variance.**
For the two-class Leslie matrix of the page, with serially independent
nonnegative fertilities, there is a law `μ` of mean `3/2` and variance `1`
whose stochastic growth rate is larger both than that of the two-point law
with equal chances of `1` and `2` — same mean, the smaller variance `1/4`, so
the exact rate is not decreasing in the variance, as the small-noise
expression is, which is the page's comparison — and than that of the
two-point law with equal chances of `1/2` and `5/2`, which has the same mean
and the same variance as `μ`, so the exact rate is not a function of the mean
and the variance alone. That second comparison is added here; the page makes
only the first. The three rates are the limits `a`, `a₁` and `a₂`.

The source does not prove this; the page states it as a counterexample to
reading the small-noise expression as a law about the exact rate.

Source: the page, against M. H. Price and J. H. Jones, "Fitness-maximizers
employ pessimistic probability weighting for decisions under risk", Evol.
Hum. Sci. 2 (2020), e28, Section 5 with Table 1. -/
theorem_wanted exists_growthRate_gt_of_same_mean :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      (∫ x, x ∂μ) = 3 / 2 ∧ (∫ x, (x - 3 / 2) ^ 2 ∂μ) = 1 ∧
      ∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧
        ∃ a a₁ a₂ : ℝ, a₁ < a ∧ a₂ < a ∧
          (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
            Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
              Real.log (∑ i, (orbitProduct shift
                (fun η => exampleLeslie (η 0)) m ω *ᵥ ζ) i)) atTop (𝓝 a)) ∧
          (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
              (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac 2)),
            Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
              Real.log (∑ i, (orbitProduct shift
                (fun η => exampleLeslie (η 0)) m ω *ᵥ ζ) i)) atTop (𝓝 a₁)) ∧
          ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
              (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 / 2 : ℝ) + Measure.dirac (5 / 2))),
            Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
              Real.log (∑ i, (orbitProduct shift
                (fun η => exampleLeslie (η 0)) m ω *ᵥ ζ) i)) atTop (𝓝 a₂)

end WantedExt.Biology.PopulationDynamics.SmallNoiseGrowthWanted
