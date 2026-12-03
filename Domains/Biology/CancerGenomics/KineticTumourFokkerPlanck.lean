/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourGrowth

/-!
# Equilibria of the Fokker–Planck limit of kinetic tumour growth

The statement of Medaglia et al. on the equilibria of the Fokker–Planck equation
`∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]` with no flux at `x = 0`, assembled from
the model of `Domains.Biology.CancerGenomics.KineticTumourGrowth`: for Gompertz growth (`δ = 0`)
the unique equilibrium is lognormal, with every moment finite; for von Bertalanffy growth
(`δ < 0`) it is an Amoroso (generalized inverse gamma) law whose moments of order at least its
shape `k` are infinite; and the Amoroso equilibria tend to the lognormal one as `δ → 0⁻`. The
clinical parameters `z` enter only through `μ`, `σ` and `x_L`, so the statement holds for each
fixed `z`.

## Main results

* `fokkerPlanck_equilibria`.

## References

* A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini,
  A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of
  tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics
  141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>; preprint
  arXiv:2110.05814, Section 2.2.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck

open Filter Topology Set MeasureTheory
open Domains.Biology.CancerGenomics.KineticTumourGrowth

/-- **Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty.** Let
`μ > 0`, `σ ≠ 0` and `x_L > 0`, write `γ = σ² / μ`, and consider the Fokker–Planck equation
`∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]` with no flux at `x = 0`, where
`Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)` for `δ ≠ 0` and `Φ_0(y) = -(μ / 2) log y`
(`IsNoFluxEquilibrium`: stationary probability densities on `(0, ∞)` with no flux at `0`).

1. **Gompertz growth (`δ = 0`).** The lognormal density
   `f^∞(x) = exp(-(log x - k)² / (2 γ)) / (√(2 π γ) x)`, `k = log x_L - γ`
   (`lognormalEquilibrium`), is a no-flux equilibrium, every no-flux equilibrium equals it on
   `(0, ∞)`, and every power moment `∫_{(0, ∞)} x ^ n f^∞(x) dx` is finite (thin tails).
2. **von Bertalanffy growth (`δ < 0`).** The Amoroso density
   `f^∞(x) = (|δ| / Γ(k / |δ|)) θ ^ k / x ^ (k + 1) exp(-(θ / x) ^ |δ|)`, with
   `k = 1 / (γ |δ|) + 1` and `θ = x_L (1 / (γ δ²)) ^ (1 / |δ|)` (`amorosoEquilibrium`,
   `amorosoShape`, `amorosoScale`), is a no-flux equilibrium, every no-flux equilibrium equals
   it on `(0, ∞)`, and `x ↦ x ^ n f^∞(x)` is integrable on `(0, ∞)` exactly when `n < k`
   (fat, polynomially decaying tails).
3. **Gompertz limit.** For every `x > 0` the Amoroso equilibrium at `x` tends to the lognormal
   equilibrium at `x` as `δ → 0⁻`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (11), (12) and (13) and the
lognormal and Amoroso densities after equation (13). -/
theorem fokkerPlanck_equilibria {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL) :
    (IsNoFluxEquilibrium μ σ xL 0 (lognormalEquilibrium μ σ xL) ∧
      (∀ f, IsNoFluxEquilibrium μ σ xL 0 f → EqOn f (lognormalEquilibrium μ σ xL) (Ioi 0)) ∧
      ∀ n : ℝ, IntegrableOn (fun x => x ^ n * lognormalEquilibrium μ σ xL x) (Ioi 0)) ∧
    (∀ δ, δ < 0 →
      IsNoFluxEquilibrium μ σ xL δ (amorosoEquilibrium μ σ xL δ) ∧
      (∀ f, IsNoFluxEquilibrium μ σ xL δ f → EqOn f (amorosoEquilibrium μ σ xL δ) (Ioi 0)) ∧
      ∀ n : ℝ, IntegrableOn (fun x => x ^ n * amorosoEquilibrium μ σ xL δ x) (Ioi 0) ↔
        n < amorosoShape μ σ δ) ∧
    ∀ x, 0 < x → Tendsto (fun δ => amorosoEquilibrium μ σ xL δ x) (𝓝[<] 0)
      (𝓝 (lognormalEquilibrium μ σ xL x)) :=
  ⟨⟨isNoFluxEquilibrium_lognormalEquilibrium hμ hσ hxL,
      fun _ hf => eqOn_lognormalEquilibrium hμ hσ hxL hf,
      fun n => integrableOn_rpow_mul_lognormalEquilibrium xL n hμ hσ⟩,
    fun _ hδ => ⟨isNoFluxEquilibrium_amorosoEquilibrium hμ hσ hxL hδ,
      fun _ hf => eqOn_amorosoEquilibrium hμ hσ hxL hδ hf,
      fun n => integrableOn_rpow_mul_amorosoEquilibrium_iff n hμ hσ hxL hδ⟩,
    fun _ hx => tendsto_amorosoEquilibrium_lognormalEquilibrium hμ hσ hxL hx⟩

end Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
