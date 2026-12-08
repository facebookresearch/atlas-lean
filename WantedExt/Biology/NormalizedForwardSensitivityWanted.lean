/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Domains.Biology.Epidemiology.NextGenerationMatrix

@[expose] public section

namespace WantedExt.Biology.NormalizedForwardSensitivityWanted

open Filter
open scoped Topology Asymptotics

/-- The normalized forward sensitivity (elasticity) of `Q` at `θ`: `θ` times the logarithmic
derivative of `Q` at `θ`, that is `θ * deriv Q θ / Q θ`. -/
noncomputable def normalizedSensitivity (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ * logDeriv Q θ

/-- Sensitivity in one coordinate, with all other parameters held fixed. -/
noncomputable def coordinateSensitivity {ι : Type*} [DecidableEq ι]
    (Q : (ι → ℝ) → ℝ) (θ : ι → ℝ) (k : ι) : ℝ :=
  normalizedSensitivity (fun t => Q (Function.update θ k t)) (θ k)

/-- A finite product of real powers with a parameter-independent coefficient. -/
noncomputable def powerProduct {ι : Type*} (s : Finset ι) (c : ℝ)
    (p θ : ι → ℝ) : ℝ :=
  c * ∏ k ∈ s, (θ k) ^ (p k)

/-- The normalized forward sensitivity index of a positive differentiable quantity with
respect to a positive parameter is its derivative times the parameter divided by the quantity,
and equals the derivative of `log Q (exp u)` at `u = log θ`. Its first-order relative response
to a relative parameter increment `ε` is the index times `ε`.

The index obeys the products-of-powers, product, real-power, positive-sum, locally active
maximum, and positive unit-rescaling laws. For dependence through a positive dimensionless
multiplicative group, coordinate indices are the group's exponents times one common index.
The displayed products are finite products, with arbitrary real exponents. Positivity and
pointwise differentiability are the definition's background conditions; the maximum requires
strict dominance in a neighborhood. Epidemiological quantities may in particular be the
existing `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0` along parameterized matrices.

Sources: N. Chitnis, J. M. Hyman and J. M. Cushing, "Determining important parameters in the
spread of malaria through the sensitivity analysis of a mathematical model", Bulletin of
Mathematical Biology 70 (2008), 1272–1296, https://doi.org/10.1007/s11538-008-9299-0;
F. B. Agusto and I. M. ELmojtaba, "Optimal control and cost-effective analysis of
malaria/visceral leishmaniasis co-infection", PLoS ONE 12 (2017), e0171102, Section 3,
Eq. (2) and Table 4, https://doi.org/10.1371/journal.pone.0171102;
A. Din, Y. Li, T. Khan and G. Zaman, "Mathematical analysis of spread and control of the
novel corona virus (COVID-19) in China", Chaos, Solitons & Fractals 141 (2020), 110286,
Section 5.1, https://doi.org/10.1016/j.chaos.2020.110286. -/
public theorem_wanted normalized_forward_sensitivity :
    (∀ (Q : ℝ → ℝ) (θ : ℝ), 0 < θ → 0 < Q θ → DifferentiableAt ℝ Q θ →
      normalizedSensitivity Q θ = deriv Q θ * θ / Q θ ∧
      normalizedSensitivity Q θ =
        deriv (fun u => Real.log (Q (Real.exp u))) (Real.log θ) ∧
      (fun ε => (Q (θ * (1 + ε)) - Q θ) / Q θ -
        normalizedSensitivity Q θ * ε) =o[𝓝 0] (fun ε : ℝ => ε)) ∧
    (∀ (ι : Type*) [DecidableEq ι] (s : Finset ι) (c : ℝ) (p θ : ι → ℝ),
      (∀ k ∈ s, 0 < θ k) → 0 < powerProduct s c p θ →
      ∀ k ∈ s, coordinateSensitivity (powerProduct s c p) θ k = p k) ∧
    (∀ (Q₁ Q₂ : ℝ → ℝ) (θ : ℝ), 0 < θ → 0 < Q₁ θ → 0 < Q₂ θ →
      DifferentiableAt ℝ Q₁ θ → DifferentiableAt ℝ Q₂ θ →
      normalizedSensitivity (fun t => Q₁ t * Q₂ t) θ =
        normalizedSensitivity Q₁ θ + normalizedSensitivity Q₂ θ) ∧
    (∀ (Q : ℝ → ℝ) (θ p : ℝ), 0 < θ → 0 < Q θ → DifferentiableAt ℝ Q θ →
      normalizedSensitivity (fun t => (Q t) ^ p) θ = p * normalizedSensitivity Q θ) ∧
    (∀ (Q₁ Q₂ : ℝ → ℝ) (θ : ℝ), 0 < θ → 0 < Q₁ θ → 0 < Q₂ θ →
      DifferentiableAt ℝ Q₁ θ → DifferentiableAt ℝ Q₂ θ →
      normalizedSensitivity (fun t => Q₁ t + Q₂ t) θ =
        Q₁ θ / (Q₁ θ + Q₂ θ) * normalizedSensitivity Q₁ θ +
        Q₂ θ / (Q₁ θ + Q₂ θ) * normalizedSensitivity Q₂ θ) ∧
    (∀ (Q₁ Q₂ : ℝ → ℝ) (θ : ℝ), 0 < θ → 0 < Q₁ θ →
      DifferentiableAt ℝ Q₁ θ → (∀ᶠ t in 𝓝 θ, Q₂ t < Q₁ t) →
      normalizedSensitivity (fun t => max (Q₁ t) (Q₂ t)) θ =
        normalizedSensitivity Q₁ θ) ∧
    (∀ (Q : ℝ → ℝ) (θ a b : ℝ), 0 < θ → 0 < Q θ →
      DifferentiableAt ℝ Q θ → 0 < a → 0 < b →
      normalizedSensitivity (fun t => b * Q (t / a)) (a * θ) =
        normalizedSensitivity Q θ) ∧
    (∀ (ι : Type*) [DecidableEq ι] (s : Finset ι) (c : ℝ) (p θ : ι → ℝ)
      (F : ℝ → ℝ), (∀ k ∈ s, 0 < θ k) → 0 < powerProduct s c p θ →
      0 < F (powerProduct s c p θ) → DifferentiableAt ℝ F (powerProduct s c p θ) →
      ∀ k ∈ s, coordinateSensitivity (fun x => F (powerProduct s c p x)) θ k =
        p k * normalizedSensitivity F (powerProduct s c p θ))

end WantedExt.Biology.NormalizedForwardSensitivityWanted
