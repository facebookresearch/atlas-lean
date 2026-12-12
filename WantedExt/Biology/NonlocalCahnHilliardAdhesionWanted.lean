/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Nonlocal Cahn–Hilliard model of tumor cell adhesion

Long-range cell-to-cell adhesion replaces the gradient term of the Ginzburg–Landau energy of the
Cahn–Hilliard tumor-growth model by an interaction term built from a convolution kernel. On a
bounded domain `Ω ⊆ ℝᵈ`, with tumor volume fraction `φ_T`, nutrient concentration `φ_σ`,
double-well potential `Ψ`, nutrient diffusivity `D_σ > 0`, chemotaxis parameter `χ_c > 0` and
kernel `J`, the free energy is

`E(φ_T, φ_σ) = ∫_Ω (Ψ(φ_T) + (D_σ / 2) φ_σ ^ 2 - χ_c φ_T φ_σ) dx`
`+ (1 / 4) ∫_Ω ∫_Ω J(x - y) (φ_T(x) - φ_T(y)) ^ 2 dy dx`,

its variational derivatives are `μ_T = Ψ'(φ_T) - χ_c φ_σ + φ_T (J * 1) - J * φ_T` and
`μ_σ = D_σ φ_σ - χ_c φ_T`, where `(J * u)(x) = ∫_Ω J(x - y) u(y) dy`, and with a velocity field
`v`, mobilities `M_T, M_σ > 0` and reaction terms `S_T, S_σ` the model reads

`∂ₜφ_T + div(φ_T v) = div(M_T φ_T ^ 2 (1 - φ_T) ^ 2 ∇μ_T) + S_T(φ_T, φ_σ)`,
`∂ₜφ_σ + div(φ_σ v) = div(M_σ ∇μ_σ) + S_σ(φ_T, φ_σ)`.

The equation for `φ_T` is second order in space instead of fourth order.

## Main definitions

* `IsAdhesionKernel J`: the kernel is integrable, even and nonnegative, and not zero almost
  everywhere.
* `kernelConv Ω J u`: the interaction `(J * u)(x) = ∫_Ω J(x - y) u(y) dy`.
* `freeEnergy Ω Ψ J Dσ χc φT φσ`: the free energy `E(φ_T, φ_σ)`.
* `tumorChemicalPotential`, `nutrientChemicalPotential`: the potentials `μ_T` and `μ_σ`.
* `IsSolutionOn`: a classical solution of the model on a time interval.

## Main statements

* `hasDerivAt_freeEnergy`: `μ_T` and `μ_σ` are the first variations of `E`.

## Conventions

* Space is `Fin d → ℝ`, with the gradient `grad` and the divergence `divergence` of
  `MathlibExt.Probability.FokkerPlanck`, as in the local model of
  `WantedExt.Biology.CahnHilliardTumorGrowthWanted`. Functions of time and space are curried,
  `u : ℝ → (Fin d → ℝ) → ℝ`.
* Integrals are Lebesgue integrals, `0` when the integrand is not integrable, and `deriv` is `0`
  where its function is not differentiable; `IsSolutionOn` carries the regularity that makes
  every derivative of the system a classical one.
* `IsSolutionOn` takes the wells of `Ψ` at `0` and `1` and keeps `φ_T` in `[0, 1]`, the range of
  a volume fraction, as the local model of
  `WantedExt.Biology.CahnHilliardTumorGrowthWanted` does.
* The nonlocal Cahn–Hilliard–nutrient tumour model of Frigeri, Lam and Rocca in
  `Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient` is a different system: it has no
  velocity field, its order parameter has pure phases `±1`, and its chemical potential carries
  the constants `A` and `B`. Its interaction `Params.kernelConv`, and the interactions
  `Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification.conv` and
  `Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.Model.convolve`, are stated on
  Euclidean space, so the interaction here is stated again on `Fin d → ℝ`, the space this
  module's gradient and divergence live on.

## References

* M. Fritz, "Tumor evolution models of phase-field type with nonlocal effects and angiogenesis",
  *Bull. Math. Biol.* 85 (2023), 44, <https://doi.org/10.1007/s11538-023-01151-6>,
  Section 2.4.1, Equation 2.10.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Probability.FokkerPlanck (grad divergence)

namespace WantedExt.Biology.NonlocalCahnHilliardAdhesionWanted

variable {d : ℕ}

/-- **Adhesion kernel.** The convolution kernel `J : ℝᵈ → ℝ` is integrable for the Lebesgue
measure, even, `J(-x) = J(x)`, and attractive: `J(x) ≥ 0` at every `x`, and `J` is not zero
almost everywhere.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1 (the convolution kernel of
Equation 2.10), which assumes only the symmetry `J(-x) = J(x)`; the source does not state that
`J` is integrable, nonnegative or nonzero, which the adhesion reading of the kernel adds. -/
def IsAdhesionKernel (J : (Fin d → ℝ) → ℝ) : Prop :=
  Integrable J ∧ (∀ x, J (-x) = J x) ∧ (∀ x, 0 ≤ J x) ∧ ¬ J =ᵐ[volume] 0

/-- **Nonlocal interaction.** `(J * u)(x) = ∫_Ω J(x - y) u(y) dy`, the kernel `J` applied to `u`
over the domain `Ω`.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1 (the terms `J * 1` and
`J * φ_T` of Equation 2.10). -/
noncomputable def kernelConv (Ω : Set (Fin d → ℝ)) (J u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ y in Ω, J (x - y) * u y

/-- **Free energy of the nonlocal model.**
`E(φ_T, φ_σ) = ∫_Ω (Ψ(φ_T) + (D_σ / 2) φ_σ ^ 2 - χ_c φ_T φ_σ) dx`
`+ (1 / 4) ∫_Ω ∫_Ω J(x - y) (φ_T(x) - φ_T(y)) ^ 2 dy dx`: the energy of the Cahn–Hilliard
tumor-growth model with its gradient term replaced by the interaction of the kernel `J`, with
the nutrient term `(D_σ / 2) φ_σ ^ 2` and the chemotaxis term `-χ_c φ_T φ_σ`.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1 (the energy preceding
Equation 2.10). -/
noncomputable def freeEnergy (Ω : Set (Fin d → ℝ)) (Ψ : ℝ → ℝ) (J : (Fin d → ℝ) → ℝ)
    (Dσ χc : ℝ) (φT φσ : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x in Ω, (Ψ (φT x) + Dσ / 2 * φσ x ^ 2 - χc * φT x * φσ x)) +
    1 / 4 * ∫ x in Ω, ∫ y in Ω, J (x - y) * (φT x - φT y) ^ 2

/-- **Chemical potential of the tumor phase.**
`μ_T(x) = Ψ'(φ_T(x)) - χ_c φ_σ(x) + φ_T(x) (J * 1)(x) - (J * φ_T)(x)`, with `Ψ' = deriv Ψ` and
`J * u` the nonlocal interaction `kernelConv`.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1, Equation 2.10 (the equation
for `μ_T`). -/
noncomputable def tumorChemicalPotential (Ω : Set (Fin d → ℝ)) (Ψ : ℝ → ℝ)
    (J : (Fin d → ℝ) → ℝ) (χc : ℝ) (φT φσ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv Ψ (φT x) - χc * φσ x + φT x * kernelConv Ω J 1 x - kernelConv Ω J φT x

/-- **Chemical potential of the nutrient.** `μ_σ(x) = D_σ φ_σ(x) - χ_c φ_T(x)`.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1, Equation 2.10 (the term
`D_σ φ_σ - χ_c φ_T` of the nutrient equation). -/
noncomputable def nutrientChemicalPotential (Dσ χc : ℝ) (φT φσ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  Dσ * φσ x - χc * φT x

/-- **Classical solution of the nonlocal Cahn–Hilliard model of tumor cell adhesion on `I`.**
The data are the bounded domain `Ω ⊆ ℝᵈ`, open and connected, the potential `Ψ`, which attains
its minimum over `ℝ` at `0` and at `1` and is `C¹` at each point of `[0, 1]`, the adhesion
kernel `J` (`IsAdhesionKernel`), the nutrient diffusivity `D_σ > 0`, the chemotaxis parameter
`χ_c > 0`, the mobilities `M_T, M_σ > 0`, the reaction terms `S_T, S_σ` and the velocity field
`v`; the unknowns are the tumor volume fraction `φ_T` and the nutrient concentration `φ_σ`.
With `μ_T` the tumor chemical potential (`tumorChemicalPotential`) and `μ_σ` the nutrient
chemical potential (`nutrientChemicalPotential`) of `(φ_T, φ_σ)`, the system holds at every
time of `I` and every point of `Ω`:

* `∂ₜφ_T + div(φ_T v) = div(M_T φ_T ^ 2 (1 - φ_T) ^ 2 ∇μ_T) + S_T(φ_T, φ_σ)`,
* `∂ₜφ_σ + div(φ_σ v) = div(M_σ ∇μ_σ) + S_σ(φ_T, φ_σ)`.

At every time of `I` and every point `x` of the closure of `Ω`: `φ_T(t, x) ∈ [0, 1]`, the
volume-fraction range; `φ_T`, `φ_σ` and `v` are `C¹` in time and space near `(t, x)`; and
`φ_T(t, ·)`, `φ_σ(t, ·)` and `μ_T(t, ·)` are `C²` near `x`, so that each derivative of the
system above is a classical one.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1, Equation 2.10. The source
states the system there and assumes only the symmetry of `J`; the bounded domain, the positive
mobility of `M φ ^ 2 (1 - φ) ^ 2` and the chemotaxis parameter `χ_c > 0` are the paper's
conventions, while the integrability, nonnegativity and nontriviality of `J`, the minima of
`Ψ` at `0` and `1`, the range of `φ_T`, `D_σ > 0` and the regularity are the conditions under
which this definition reads the model. -/
structure IsSolutionOn (Ω : Set (Fin d → ℝ)) (I : Set ℝ) (Ψ : ℝ → ℝ) (J : (Fin d → ℝ) → ℝ)
    (Dσ χc MT Mσ : ℝ) (ST Sσ : ℝ → ℝ → ℝ) (v : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (φT φσ : ℝ → (Fin d → ℝ) → ℝ) : Prop where
  /-- The domain is bounded, open and connected. -/
  domain : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω
  /-- The kernel is integrable, even and attractive. -/
  kernel : IsAdhesionKernel J
  /-- The potential has its minima at zero and one and a derivative on the range of `φ_T`. -/
  potential : IsMinOn Ψ univ 0 ∧ IsMinOn Ψ univ 1 ∧ ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ r
  /-- The nutrient diffusivity is positive. -/
  diffusivity_pos : 0 < Dσ
  /-- The chemotaxis parameter is positive. -/
  chemotaxis_pos : 0 < χc
  /-- The mobility of the tumor phase is positive. -/
  mobility_tumor_pos : 0 < MT
  /-- The mobility of the nutrient is positive. -/
  mobility_nutrient_pos : 0 < Mσ
  /-- The tumor volume fraction takes values in `[0, 1]`. -/
  fraction_mem : ∀ t ∈ I, ∀ x ∈ closure Ω, φT t x ∈ Icc (0 : ℝ) 1
  /-- Near the spatial closure, `φ_T` and `φ_σ` are `C¹` in time and space and `C²` in space,
  `v` is `C¹`, and `μ_T` is `C²` in space, so that every derivative of the system below is a
  classical one. -/
  regularity : ∀ t ∈ I, ∀ x ∈ closure Ω,
    ContDiffAt ℝ 1 (Function.uncurry φT) (t, x) ∧
    ContDiffAt ℝ 1 (Function.uncurry φσ) (t, x) ∧
    ContDiffAt ℝ 1 (Function.uncurry v) (t, x) ∧
    ContDiffAt ℝ 2 (φT t) x ∧ ContDiffAt ℝ 2 (φσ t) x ∧
    ContDiffAt ℝ 2 (tumorChemicalPotential Ω Ψ J χc (φT t) (φσ t)) x
  /-- The equation of the tumor volume fraction. -/
  tumor_eq : ∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun τ => φT τ x) t + divergence (fun y => φT t y • v t y) x =
      divergence (fun y => (MT * φT t y ^ 2 * (1 - φT t y) ^ 2) •
        grad (tumorChemicalPotential Ω Ψ J χc (φT t) (φσ t)) y) x + ST (φT t x) (φσ t x)
  /-- The equation of the nutrient concentration. -/
  nutrient_eq : ∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun τ => φσ τ x) t + divergence (fun y => φσ t y • v t y) x =
      divergence (fun y => Mσ • grad (nutrientChemicalPotential Dσ χc (φT t) (φσ t)) y) x +
        Sσ (φT t x) (φσ t x)

/-- **The chemical potentials are the first variations of the free energy.** Let `Ω ⊆ ℝᵈ` be
measurable and bounded, let `Ψ : ℝ → ℝ` be continuously differentiable, let `J : ℝᵈ → ℝ` be
integrable and even, `J(-x) = J(x)`, let `D_σ, χ_c ∈ ℝ`, and let `φ_T`, `φ_σ` and `η` be
measurable functions on `ℝᵈ` with `|φ_T| ≤ C`, `|φ_σ| ≤ C` and `|η| ≤ C`. Let
`E(φ_T, φ_σ) = ∫_Ω (Ψ(φ_T) + (D_σ / 2) φ_σ ^ 2 - χ_c φ_T φ_σ) dx`
`+ (1 / 4) ∫_Ω ∫_Ω J(x - y) (φ_T(x) - φ_T(y)) ^ 2 dy dx`,
`(J * u)(x) = ∫_Ω J(x - y) u(y) dy`, `μ_T = Ψ'(φ_T) - χ_c φ_σ + φ_T (J * 1) - J * φ_T` and
`μ_σ = D_σ φ_σ - χ_c φ_T`. Then:

* `s ↦ E(φ_T + s η, φ_σ)` has derivative `∫_Ω η μ_T dx` at `s = 0`, and
* `s ↦ E(φ_T, φ_σ + s η)` has derivative `∫_Ω η μ_σ dx` at `s = 0`.

Source: M. Fritz, *Bull. Math. Biol.* 85 (2023), 44, Section 2.4.1 (the chemical potentials
`μ_T = δE/δφ_T` and `μ_σ = δE/δφ_σ` of Equation 2.10), which states them with no regularity
hypotheses; the measurability and boundedness hypotheses are this statement's. -/
theorem_wanted hasDerivAt_freeEnergy (Ω : Set (Fin d → ℝ)) (hΩ : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) (J : (Fin d → ℝ) → ℝ)
    (hJint : Integrable J) (hJeven : ∀ x, J (-x) = J x) (Dσ χc C : ℝ)
    (φT φσ η : (Fin d → ℝ) → ℝ) (hφT : Measurable φT) (hφσ : Measurable φσ) (hη : Measurable η)
    (hφTbdd : ∀ x, |φT x| ≤ C) (hφσbdd : ∀ x, |φσ x| ≤ C) (hηbdd : ∀ x, |η x| ≤ C) :
    HasDerivAt (fun s : ℝ => freeEnergy Ω Ψ J Dσ χc (φT + s • η) φσ)
        (∫ x in Ω, η x * tumorChemicalPotential Ω Ψ J χc φT φσ x) 0 ∧
      HasDerivAt (fun s : ℝ => freeEnergy Ω Ψ J Dσ χc φT (φσ + s • η))
        (∫ x in Ω, η x * nutrientChemicalPotential Dσ χc φT φσ x) 0

end WantedExt.Biology.NonlocalCahnHilliardAdhesionWanted
