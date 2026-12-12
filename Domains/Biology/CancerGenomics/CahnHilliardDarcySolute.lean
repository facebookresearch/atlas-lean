/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MathlibExt.Analysis.PDE.PoissonDirichlet

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak solutions of a Cahn–Hilliard–Darcy tumour model with solute transport

Garcke and Lam study, on a bounded domain `Ω ⊂ ℝᵈ` (`d = 2, 3`) with `C³` boundary `Γ`, the
system

* `div v = Γ_v(φ, σ)`,
* `∂ₜφ + div (φ v) = div (m(φ) ∇μ) + Γ_φ(φ, σ)`,
* `μ = A Ψ'(φ) - B Δφ - χ σ`,
* `0 = Δσ - h(φ) σ`,

with `∂ₙφ = 0`, `σ = 1` on `Γ`, `φ(0) = φ₀`, source terms `Γ_v = b_v(φ) σ + f_v(φ)`,
`Γ_φ = b_φ(φ) σ + f_φ(φ)`, and three closures of Darcy's law: a Dirichlet condition `q = 0` for
the pressure `q` in `v = -K (∇q + φ ∇(μ + χσ))`, with `m(φ) ∂ₙμ = φ v · n` on `Γ`, and a Robin
condition `K ∂ₙp = a (g - p)` for the pressure `p` in `v = -K (∇p - (μ + χσ) ∇φ)`, with `μ = 0`
or `∂ₙμ = 0` on `Γ`.

This module defines the data of the model, Assumption 2.1, the spaces the weak formulation uses
(time-dependent Sobolev classes, weak time derivatives with values in a dual space, traces on the
boundary with its surface measure) and the three notions of weak solution (Definitions 2.1–2.3).
It proves that constants have the expected weak derivatives, that a time-independent function has
weak time derivative `0`, and that the zero function lies in `H¹₀(Ω)` and has zero trace.

## Conventions

* Space is `E d = EuclideanSpace ℝ (Fin d)` with Lebesgue measure; time-dependent functions are
  maps `ℝ → E d → ℝ`, read on `Q = (0, T) × Ω`.
* All integrals are Lebesgue integrals; every weak identity of this module also asserts that its
  integrand is integrable, so no identity holds through the convention `∫ f = 0` for
  non-integrable `f`.
* Weak derivatives of every order require the function and the derivative to be locally
  integrable on `Ω`.

## References

* H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
  dependent source terms*, arXiv:1611.00234v2 (2018): system (1.1), Darcy closures (1.2),
  Assumption 2.1, Definitions 2.1–2.3, Theorems 2.1–2.3.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  CRC Press (2015), Section 2.1: the normalized Hausdorff measure `ℋˢ`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), Section 5.2.1 (weak
  derivatives) and Section 5.5 (traces).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn MemH1On MemH10On)

variable {d : ℕ}

/-! ### Domains, measures and weak derivatives -/

/-- **Bounded `C³` domain.** `Ω ⊆ ℝᵈ` is open, connected and bounded, and near each boundary point
`x₀ ∈ ∂Ω` it is the sublevel set of a `C³` function with nonzero derivative at `x₀`: there are
`r > 0` and `ρ ∈ C³(ℝᵈ)` with `Dρ(x₀) ≠ 0` and `Ω ∩ B(x₀, r) = {x ∈ B(x₀, r) : ρ(x) < 0}`
(the local defining-function description of a `C³` boundary).

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Assumption 2.1 (A1), "a bounded domain with
`C³`-boundary". -/
def IsBoundedC3Domain (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ ρ : E d → ℝ, ContDiff ℝ 3 ρ ∧ fderiv ℝ ρ x₀ ≠ 0 ∧
      Ω ∩ Metric.ball x₀ r = {x | x ∈ Metric.ball x₀ r ∧ ρ x < 0}

/-- **Surface measure on the boundary.** The normalized `(d - 1)`-dimensional Hausdorff measure
`ℋ^{d-1} = (ω_{d-1} / 2^{d-1}) μH[d - 1]` restricted to the boundary `∂Ω`, where `μH[s]` is
Mathlib's Hausdorff measure (built from `diam^s`) and `ω_{d-1}` is the Lebesgue measure of the
unit ball of `ℝ^{d-1}`.

Source: L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
ed. (2015), Section 2.1, Definition 2.1 (normalization `ω_s (diam C / 2)^s`). -/
noncomputable def surfaceMeasure (Ω : Set (E d)) : Measure (E d) :=
  (volume (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d - 1)) •
    (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier Ω)

/-- **Space-time measure.** Lebesgue measure on the cylinder `Q = (0, T) × Ω`, as the product of
the restrictions of Lebesgue measure to `(0, T)` and to `Ω`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Section 1 (`Q := Ω × (0, T)`). -/
noncomputable def spaceTimeMeasure (Ω : Set (E d)) (T : ℝ) : Measure (ℝ × E d) :=
  (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)

/-- **Lateral measure.** The product of Lebesgue measure on `(0, T)` and `surfaceMeasure Ω`, a
measure on `Σ = (0, T) × ∂Ω`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Section 1 (`Σ := Γ × (0, T)`). -/
noncomputable def lateralMeasure (Ω : Set (E d)) (T : ℝ) : Measure (ℝ × E d) :=
  (volume.restrict (Ioo 0 T)).prod (surfaceMeasure Ω)

/-- **Weak mixed derivative on an open set.** For a multi-index `α`, `g` is the weak derivative
`D^α u` on `Ω` when `u` and `g` are locally integrable on `Ω` and
`∫_Ω u D^α ψ = (-1)^{|α|} ∫_Ω g ψ` for every `ψ ∈ C_c^∞(Ω)`; `D^α ψ` is the classical mixed
partial derivative `mixedDeriv α ψ`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.2.1,
definition of the weak derivative. -/
def IsWeakMixedDerivOn (Ω : Set (E d)) (α : Fin d → ℕ) (u g : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ ψ : E d → ℝ, IsTestFunctionOn Ω ψ →
      ∫ x in Ω, u x * mixedDeriv α ψ x = (-1) ^ (∑ i, α i) * ∫ x in Ω, g x * ψ x

/-- **`H¹` function with a given weak gradient.** `u ∈ L²(Ω)` and, for every `i`, `G i ∈ L²(Ω)`
is the weak partial derivative `∂ᵢu` on `Ω` (the multi-index `Pi.single i 1`).

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.2.2
(`H¹ = W^{1,2}`). -/
def HasL2GradOn (Ω : Set (E d)) (u : E d → ℝ) (G : Fin d → E d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (G i) 2 (volume.restrict Ω) ∧ IsWeakMixedDerivOn Ω (Pi.single i 1) u (G i)

/-- **Trace on the boundary.** `τ ∈ L²(∂Ω)` (for `surfaceMeasure Ω`) is the trace of `u` when
`u ∈ H¹(Ω)` with some weak gradient `G` and there are `ψₖ ∈ C_c^∞(ℝᵈ)` with `ψₖ → u` and
`∂ᵢψₖ → G i` in `L²(Ω)` for every `i`, and `ψₖ → τ` in `L²(∂Ω)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.5, Theorem 1
(the trace operator, defined in its proof as the limit of the boundary values of smooth
approximants). -/
def IsTraceOn (Ω : Set (E d)) (u τ : E d → ℝ) : Prop :=
  MemLp τ 2 (surfaceMeasure Ω) ∧ ∃ G : Fin d → E d → ℝ, HasL2GradOn Ω u G ∧
    ∃ ψ : ℕ → E d → ℝ, (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k)) ∧
      Tendsto (fun k => eLpNorm (ψ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (ψ k) - G i) 2 (volume.restrict Ω))
        atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (ψ k - τ) 2 (surfaceMeasure Ω)) atTop (𝓝 0)

/-- **Integrable with vanishing integral.** `F` is integrable on `Ω` and `∫_Ω F = 0`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.1, the identities (2.1b)–(2.1e),
each of the form `0 = ∫_Ω F`. -/
def IntegralVanishesOn (Ω : Set (E d)) (F : E d → ℝ) : Prop :=
  IntegrableOn F Ω ∧ ∫ x in Ω, F x = 0

/-! ### Time-dependent classes -/

/-- **Time-dependent Sobolev class `L^p(0, T; H^k(Ω))`.** The family `D α` (for multi-indices
`α` with `|α| ≤ k`) consists of the weak spatial derivatives of `u`: `D 0 = u`; each `D α` is
a.e. strongly measurable on `Q` (as a function of `(t, x)`); for a.e. `t ∈ (0, T)` and every
`|α| ≤ k`, `D α t ∈ L²(Ω)` is the weak derivative `D^α (u t)` on `Ω`; and for every `|α| ≤ k`
the function `t ↦ ‖D α t‖_{L²(Ω)}` lies in `L^p(0, T)`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (spaces `L^∞(0,T;H¹)`,
`L²(0,T;H³)`, `L²(0,T;H¹)`, `L^{8/5}(0,T;H¹)`). -/
def MemLpSobolevOn (p : ℝ≥0∞) (k : ℕ) (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ)
    (D : (Fin d → ℕ) → ℝ → E d → ℝ) : Prop :=
  D 0 = u ∧
    (∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      AEStronglyMeasurable (Function.uncurry (D α)) (spaceTimeMeasure Ω T) ∧
        MemLp (fun t => (eLpNorm (D α t) 2 (volume.restrict Ω)).toReal) p
          (volume.restrict (Ioo 0 T))) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      MemLp (D α t) 2 (volume.restrict Ω) ∧ IsWeakMixedDerivOn Ω α (u t) (D α t)

/-- **Weak time derivative in `L^p(0, T; V*)`.** For a class `V` of test functions on `Ω`
(`H¹(Ω)` or `H¹₀(Ω)`) and `w t ζ` the pairing `⟨∂ₜφ(t), ζ⟩`:

1. for every `ζ ∈ V`, both `t ↦ ∫_Ω φ(t) ζ` and `t ↦ w t ζ` are integrable on `(0, T)`;
2. there is `c ∈ L^p(0, T)` such that for a.e. `t` the map `w t` is additive and homogeneous on
   `V` and `|w t ζ| ≤ c(t) (∫_Ω ζ² + |G|²)^{1/2}` for every `ζ ∈ V` with weak gradient `G`;
3. `∫₀ᵀ θ'(t) ∫_Ω φ(t) ζ dt = -∫₀ᵀ θ(t) w t ζ dt` for every `ζ ∈ V` and every
   `θ ∈ C_c^∞(ℝ)` with support in `(0, T)`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (`∂ₜφ` in
`L^{8/5}(0,T;(H¹)*)` and in `L^{8/5}(0,T;H^{-1})`). -/
def IsDualTimeDeriv (Ω : Set (E d)) (T : ℝ) (V : (E d → ℝ) → Prop) (p : ℝ≥0∞)
    (φ : ℝ → E d → ℝ) (w : ℝ → (E d → ℝ) → ℝ) : Prop :=
  (∀ ζ, V ζ → IntegrableOn (fun t => ∫ x in Ω, φ t x * ζ x) (Ioo 0 T) ∧
    IntegrableOn (fun t => w t ζ) (Ioo 0 T)) ∧
    (∃ c : ℝ → ℝ, MemLp c p (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∀ ζ₁ ζ₂, V ζ₁ → V ζ₂ → w t (ζ₁ + ζ₂) = w t ζ₁ + w t ζ₂) ∧
        (∀ (s : ℝ) ζ, V ζ → w t (s • ζ) = s * w t ζ) ∧
        ∀ ζ G, V ζ → HasL2GradOn Ω ζ G →
          |w t ζ| ≤ c t * Real.sqrt (∫ x in Ω, (ζ x ^ 2 + ∑ i, G i x ^ 2))) ∧
    ∀ ζ, V ζ → ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv θ t * (∫ x in Ω, φ t x * ζ x)) =
        -∫ t in Ioo 0 T, θ t * w t ζ

/-- **Initial value in `C([0, T]; L²(Ω))`.** Every slice `φ t`, `t ∈ [0, T]`, lies in `L²(Ω)`,
`t ↦ φ t` is continuous from `[0, T]` into `L²(Ω)`, and `φ 0 = φ₀` a.e. in `Ω`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Section 2, paragraph after Theorem 2.3
(`φ ∈ C⁰([0,T];L²)`, so that `φ(0) = φ₀` makes sense). -/
def AttainsInitialValue (Ω : Set (E d)) (T : ℝ) (φ : ℝ → E d → ℝ) (φ₀ : E d → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (φ t) 2 (volume.restrict Ω)) ∧
    (∀ t ∈ Icc 0 T,
      Tendsto (fun s => eLpNorm (φ s - φ t) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] t) (𝓝 0)) ∧
    φ 0 =ᵐ[volume.restrict Ω] φ₀

/-! ### The model -/

/-- **Data of the Cahn–Hilliard–Darcy model.** The domain `Ω`, the final time `T`, the constants
`A`, `B` (interface), `χ` (chemotaxis), `K` (permeability), `a` (Robin coefficient), the mobility
`m`, the interpolation function `h`, the potential `Ψ`, the source coefficients `b_v`, `b_φ`,
`f_v`, `f_φ`, the boundary datum `g` on `Σ` and the initial phase field `φ₀`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), system (1.1), closures (1.2) and Assumption
2.1. -/
structure Data (d : ℕ) where
  /-- The spatial domain. -/
  Ω : Set (E d)
  /-- The final time. -/
  T : ℝ
  /-- Coefficient of `Ψ'(φ)` in the chemical potential. -/
  A : ℝ
  /-- Coefficient of `-Δφ` in the chemical potential. -/
  B : ℝ
  /-- Chemotaxis coefficient. -/
  χ : ℝ
  /-- Permeability. -/
  K : ℝ
  /-- Robin coefficient of the pressure. -/
  a : ℝ
  /-- Mobility. -/
  m : ℝ → ℝ
  /-- Interpolation function in the nutrient equation. -/
  h : ℝ → ℝ
  /-- Potential. -/
  Ψ : ℝ → ℝ
  /-- Coefficient of `σ` in the velocity source. -/
  bv : ℝ → ℝ
  /-- Coefficient of `σ` in the phase-field source. -/
  bφ : ℝ → ℝ
  /-- Nutrient-free part of the velocity source. -/
  fv : ℝ → ℝ
  /-- Nutrient-free part of the phase-field source. -/
  fφ : ℝ → ℝ
  /-- Robin boundary datum of the pressure on `Σ`. -/
  g : ℝ → E d → ℝ
  /-- Initial phase field. -/
  φ₀ : E d → ℝ

namespace Data

variable (D : Data d)

/-- **Velocity source.** `Γ_v(φ, σ) = b_v(φ) σ + f_v(φ)`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Assumption 2.1 (A4). -/
def sourceVel (φ σ : ℝ) : ℝ := D.bv φ * σ + D.fv φ

/-- **Phase-field source.** `Γ_φ(φ, σ) = b_φ(φ) σ + f_φ(φ)`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Assumption 2.1 (A4). -/
def sourcePhase (φ σ : ℝ) : ℝ := D.bφ φ * σ + D.fφ φ

/-- **Hypotheses on the Cahn–Hilliard–Darcy data (Assumption 2.1).** (A1) `d ∈ {2, 3}`, `Ω` is a
bounded `C³` domain, `a, T, A, B, χ, K > 0`, `g ∈ L²(Σ)` and `φ₀ ∈ H¹(Ω)`; (A2) `m` is continuous
with `0 < m₀ ≤ m ≤ m₁`, and `h` is continuous with `0 ≤ h ≤ 1`; (A3) `Ψ ∈ C²(ℝ)` is nonnegative and,
for some `r ∈ [0, 2]` and positive `C₁, …, C₄`, `Ψ(s) ≥ C₁ s² - C₂`, `|Ψ''(s)| ≤ C₃ (1 + |s|^r)` and
`|Ψ'(s)| ≤ C₄ (1 + Ψ(s))` for all `s`; (A4) `b_v, b_φ, f_v, f_φ` are bounded and continuous.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Assumption 2.1. -/
def SatisfiesAssumption : Prop :=
  (d = 2 ∨ d = 3) ∧ IsBoundedC3Domain D.Ω ∧
    0 < D.a ∧ 0 < D.T ∧ 0 < D.A ∧ 0 < D.B ∧ 0 < D.χ ∧ 0 < D.K ∧
    MemLp (Function.uncurry D.g) 2 (lateralMeasure D.Ω D.T) ∧ MemH1On D.Ω D.φ₀ ∧
    (Continuous D.m ∧ ∃ m₀ m₁ : ℝ, 0 < m₀ ∧ ∀ s, m₀ ≤ D.m s ∧ D.m s ≤ m₁) ∧
    (Continuous D.h ∧ ∀ s, 0 ≤ D.h s ∧ D.h s ≤ 1) ∧
    (ContDiff ℝ 2 D.Ψ ∧ (∀ s, 0 ≤ D.Ψ s) ∧
      ∃ r ∈ Icc (0 : ℝ) 2, ∃ C₁ C₂ C₃ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
        ∀ s, C₁ * s ^ 2 - C₂ ≤ D.Ψ s ∧ |deriv (deriv D.Ψ) s| ≤ C₃ * (1 + |s| ^ r) ∧
          |deriv D.Ψ s| ≤ C₄ * (1 + D.Ψ s)) ∧
    (Continuous D.bv ∧ Continuous D.bφ ∧ Continuous D.fv ∧ Continuous D.fφ ∧
      ∃ M : ℝ, ∀ s, |D.bv s| ≤ M ∧ |D.bφ s| ≤ M ∧ |D.fv s| ≤ M ∧ |D.fφ s| ≤ M)

/-- **Common part of the weak formulations.** With derivative families `Dφ` of `φ` and `Dσ` of
`σ - 1`: `φ ∈ L^∞(0,T;H¹) ∩ L²(0,T;H³)`; `v ∈ L²(Q)^d`; `σ - 1 ∈ L²(0,T;H¹₀)`;
`φ(0) = φ₀` (`AttainsInitialValue`); `0 ≤ σ ≤ 1` a.e. in `Q`; and for a.e. `t ∈ (0, T)`

* `0 = ∫_Ω (μ + χσ) ζ - A Ψ'(φ) ζ - B ∇φ · G` for every `ζ ∈ H¹(Ω)` with weak gradient `G`;
* `0 = ∫_Ω ∇σ · G + h(φ) σ ξ` for every `ξ ∈ H¹₀(Ω)` with weak gradient `G`,

where `∇φ = (Dφ (Pi.single i 1))ᵢ` and `∇σ = (Dσ (Pi.single i 1))ᵢ`, and each integrand is
integrable on `Ω`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (regularity, (2.1b),
(2.1c)). -/
def CommonPart (φ μ σ : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ)
    (Dφ Dσ : (Fin d → ℕ) → ℝ → E d → ℝ) : Prop :=
  MemLpSobolevOn ⊤ 1 D.Ω D.T φ Dφ ∧ MemLpSobolevOn 2 3 D.Ω D.T φ Dφ ∧
    (∀ i, MemLp (Function.uncurry (v i)) 2 (spaceTimeMeasure D.Ω D.T)) ∧
    MemLpSobolevOn 2 1 D.Ω D.T (fun t x => σ t x - 1) Dσ ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)), MemH10On D.Ω (fun x => σ t x - 1)) ∧
    AttainsInitialValue D.Ω D.T φ D.φ₀ ∧
    (∀ᵐ z ∂(spaceTimeMeasure D.Ω D.T), 0 ≤ σ z.1 z.2 ∧ σ z.1 z.2 ≤ 1) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)),
      (∀ ζ G, HasL2GradOn D.Ω ζ G → IntegralVanishesOn D.Ω fun x =>
        (μ t x + D.χ * σ t x) * ζ x - D.A * deriv D.Ψ (φ t x) * ζ x -
          D.B * ∑ i, Dφ (Pi.single i 1) t x * G i x) ∧
      ∀ ξ G, MemH10On D.Ω ξ → HasL2GradOn D.Ω ξ G → IntegralVanishesOn D.Ω fun x =>
        ∑ i, Dσ (Pi.single i 1) t x * G i x + D.h (φ t x) * σ t x * ξ x

/-- **Weak solution, Dirichlet closure.** `(φ, μ, σ, v, q)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dq` and a pairing `w = ∂ₜφ`: `∂ₜφ ∈ L^{8/5}(0,T;(H¹)*)`;
`μ ∈ L²(0,T;H¹)`; `q ∈ L^{8/5}(0,T;H¹₀)`; and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ζ⟩ + ∫_Ω m(φ) ∇μ · G - φ v · G - Γ_φ(φ, σ) ζ` for `ζ ∈ H¹(Ω)` with gradient `G`;
* `0 = ∫_Ω K ∇q · G - Γ_v(φ, σ) ξ + K φ ∇(μ + χσ) · G` for `ξ ∈ H¹₀(Ω)` with gradient `G`;
* `0 = ∫_Ω (v + K ∇q + K φ ∇(μ + χσ)) · y` for `y ∈ L²(Ω)^d`,

each integrand being integrable on `Ω`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.1, (2.1a)–(2.1e). -/
def IsDirichletWeakSolution (φ μ σ q : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ) : Prop :=
  ∃ (Dφ Dμ Dσ Dq : (Fin d → ℕ) → ℝ → E d → ℝ) (w : ℝ → (E d → ℝ) → ℝ),
    D.CommonPart φ μ σ v Dφ Dσ ∧ IsDualTimeDeriv D.Ω D.T (MemH1On D.Ω) (8 / 5) φ w ∧
    MemLpSobolevOn 2 1 D.Ω D.T μ Dμ ∧ MemLpSobolevOn (8 / 5) 1 D.Ω D.T q Dq ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)), MemH10On D.Ω (q t)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)),
      (∀ ζ G, HasL2GradOn D.Ω ζ G →
        IntegrableOn (fun x => ∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x -
          φ t x * ∑ i, v i t x * G i x - D.sourcePhase (φ t x) (σ t x) * ζ x) D.Ω ∧
        w t ζ + ∫ x in D.Ω, (∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x -
          φ t x * ∑ i, v i t x * G i x - D.sourcePhase (φ t x) (σ t x) * ζ x) = 0) ∧
      (∀ ξ G, MemH10On D.Ω ξ → HasL2GradOn D.Ω ξ G → IntegralVanishesOn D.Ω fun x =>
        ∑ i, D.K * Dq (Pi.single i 1) t x * G i x - D.sourceVel (φ t x) (σ t x) * ξ x +
          ∑ i, D.K * φ t x * (Dμ (Pi.single i 1) t x + D.χ * Dσ (Pi.single i 1) t x) *
            G i x) ∧
      ∀ y : Fin d → E d → ℝ, (∀ i, MemLp (y i) 2 (volume.restrict D.Ω)) →
        IntegralVanishesOn D.Ω fun x =>
          ∑ i, (v i t x + D.K * Dq (Pi.single i 1) t x +
            D.K * φ t x * (Dμ (Pi.single i 1) t x + D.χ * Dσ (Pi.single i 1) t x)) * y i x

/-- **Darcy identities with the Robin pressure condition.** For the pressure `p` with derivative
family `Dp` and boundary trace `τp`, at time `t`:

* `0 = ∫_Ω K ∇p · G - Γ_v(φ, σ) ζ - K (μ + χσ) ∇φ · G + ∫_{∂Ω} a (τp - g) τ` for every
  `ζ ∈ H¹(Ω)` with weak gradient `G` and trace `τ`, both integrands being integrable;
* `0 = ∫_Ω (v + K ∇p - K (μ + χσ) ∇φ) · y` for every `y ∈ L²(Ω)^d`, the integrand being
  integrable.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.2, (2.2b)–(2.2c). -/
def RobinDarcy (φ μ σ τp : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ)
    (Dφ Dp : (Fin d → ℕ) → ℝ → E d → ℝ) (t : ℝ) : Prop :=
  (∀ ζ G τ, HasL2GradOn D.Ω ζ G → IsTraceOn D.Ω ζ τ →
    IntegrableOn (fun x => ∑ i, D.K * Dp (Pi.single i 1) t x * G i x -
      D.sourceVel (φ t x) (σ t x) * ζ x -
        D.K * (μ t x + D.χ * σ t x) * ∑ i, Dφ (Pi.single i 1) t x * G i x) D.Ω ∧
    Integrable (fun x => D.a * (τp t x - D.g t x) * τ x) (surfaceMeasure D.Ω) ∧
    (∫ x in D.Ω, (∑ i, D.K * Dp (Pi.single i 1) t x * G i x -
      D.sourceVel (φ t x) (σ t x) * ζ x -
        D.K * (μ t x + D.χ * σ t x) * ∑ i, Dφ (Pi.single i 1) t x * G i x)) +
      ∫ x, D.a * (τp t x - D.g t x) * τ x ∂(surfaceMeasure D.Ω) = 0) ∧
  ∀ y : Fin d → E d → ℝ, (∀ i, MemLp (y i) 2 (volume.restrict D.Ω)) →
    IntegralVanishesOn D.Ω fun x =>
      ∑ i, (v i t x + D.K * Dp (Pi.single i 1) t x -
        D.K * (μ t x + D.χ * σ t x) * Dφ (Pi.single i 1) t x) * y i x

/-- **Weak solution, Robin closure.** `(φ, μ, σ, v, p)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dp`, a boundary trace `τp` and a pairing `w = ∂ₜφ`:
`∂ₜφ ∈ L^{8/5}(0,T;H^{-1})` (pairing with `H¹₀(Ω)`); `μ ∈ L²(0,T;H¹₀)`;
`p ∈ L^{8/5}(0,T;H¹)` with trace `τp ∈ L²(Σ)`; and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ξ⟩ + ∫_Ω m(φ) ∇μ · G - φ v · G - Γ_φ(φ, σ) ξ` for `ξ ∈ H¹₀(Ω)` with gradient `G`,
  the integrand being integrable;
* the identities of `RobinDarcy`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.2, with the source term `Γ_φ` of
the phase-field equation (1.1b). -/
def IsRobinWeakSolution (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ) : Prop :=
  ∃ (Dφ Dμ Dσ Dp : (Fin d → ℕ) → ℝ → E d → ℝ) (τp : ℝ → E d → ℝ) (w : ℝ → (E d → ℝ) → ℝ),
    D.CommonPart φ μ σ v Dφ Dσ ∧ IsDualTimeDeriv D.Ω D.T (MemH10On D.Ω) (8 / 5) φ w ∧
    MemLpSobolevOn 2 1 D.Ω D.T μ Dμ ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)), MemH10On D.Ω (μ t)) ∧
    MemLpSobolevOn (8 / 5) 1 D.Ω D.T p Dp ∧
    MemLp (Function.uncurry τp) 2 (lateralMeasure D.Ω D.T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)), IsTraceOn D.Ω (p t) (τp t)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)),
      (∀ ξ G, MemH10On D.Ω ξ → HasL2GradOn D.Ω ξ G →
        IntegrableOn (fun x => ∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x -
          φ t x * ∑ i, v i t x * G i x - D.sourcePhase (φ t x) (σ t x) * ξ x) D.Ω ∧
        w t ξ + ∫ x in D.Ω, (∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x -
          φ t x * ∑ i, v i t x * G i x - D.sourcePhase (φ t x) (σ t x) * ξ x) = 0) ∧
      D.RobinDarcy φ μ σ τp v Dφ Dp t

/-- **Weak solution, Neumann closure.** `(φ, μ, σ, v, p)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dp`, a boundary trace `τp` and a pairing `w = ∂ₜφ`:
`∂ₜφ ∈ L^{8/5}(0,T;(H¹)*)`; `μ ∈ L²(0,T;H¹)`; `p ∈ L^{8/5}(0,T;H¹)` with trace `τp ∈ L²(Σ)`;
and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ζ⟩ + ∫_Ω m(φ) ∇μ · G + (∇φ · v) ζ + Γ_v(φ, σ) φ ζ - Γ_φ(φ, σ) ζ` for
  `ζ ∈ H¹(Ω)` with weak gradient `G`, the integrand being integrable;
* the identities of `RobinDarcy`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.3, (2.3). -/
def IsNeumannWeakSolution (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ) : Prop :=
  ∃ (Dφ Dμ Dσ Dp : (Fin d → ℕ) → ℝ → E d → ℝ) (τp : ℝ → E d → ℝ) (w : ℝ → (E d → ℝ) → ℝ),
    D.CommonPart φ μ σ v Dφ Dσ ∧ IsDualTimeDeriv D.Ω D.T (MemH1On D.Ω) (8 / 5) φ w ∧
    MemLpSobolevOn 2 1 D.Ω D.T μ Dμ ∧
    MemLpSobolevOn (8 / 5) 1 D.Ω D.T p Dp ∧
    MemLp (Function.uncurry τp) 2 (lateralMeasure D.Ω D.T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)), IsTraceOn D.Ω (p t) (τp t)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)),
      (∀ ζ G, HasL2GradOn D.Ω ζ G →
        IntegrableOn (fun x => ∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x +
          (∑ i, Dφ (Pi.single i 1) t x * v i t x) * ζ x +
          D.sourceVel (φ t x) (σ t x) * φ t x * ζ x -
          D.sourcePhase (φ t x) (σ t x) * ζ x) D.Ω ∧
        w t ζ + ∫ x in D.Ω, (∑ i, D.m (φ t x) * Dμ (Pi.single i 1) t x * G i x +
          (∑ i, Dφ (Pi.single i 1) t x * v i t x) * ζ x +
          D.sourceVel (φ t x) (σ t x) * φ t x * ζ x -
          D.sourcePhase (φ t x) (σ t x) * ζ x) = 0) ∧
      D.RobinDarcy φ μ σ τp v Dφ Dp t

end Data

/-! ### Structural lemmas -/

/-- **Derivatives of compactly supported smooth functions integrate to zero.** If `f : V → ℝ` on
a finite-dimensional real normed space is `C^∞` with compact support and `μ` is an additive Haar
measure, then `∫ Df(x) v dμ = 0` for every direction `v`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2,
Theorem 1 (Gauss–Green), for a compactly supported integrand. -/
theorem integral_fderiv_apply_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (v : V) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have hcont : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport fun x => fderiv ℝ f x v :=
    (hfc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0])
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ => (1 : ℝ))
    (g := f) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using key

/-- **Partial derivatives preserve test functions.** If `ψ ∈ C_c^∞(U)`, then `∂ᵢψ ∈ C_c^∞(U)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.2.1 (test
functions `C_c^∞(U)`). -/
theorem isTestFunctionOn_partialDeriv {U : Set (E d)} {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ)
    (i : Fin d) : IsTestFunctionOn U (partialDeriv i ψ) := by
  obtain ⟨hs, hc, hU⟩ := hψ
  refine ⟨(contDiff_infty_iff_fderiv.mp hs).2.clm_apply contDiff_const, ?_, ?_⟩
  · exact (hc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [partialDeriv, h0])
  · refine (closure_minimal (fun x (hx : x ∈ Function.support (partialDeriv i ψ)) =>
      support_fderiv_subset ℝ (show x ∈ Function.support (fderiv ℝ ψ) from fun h0 =>
        hx (by simp [partialDeriv, h0]))) (isClosed_tsupport ψ)).trans hU

/-- **Partial derivatives of test functions integrate to zero.** If `ψ ∈ C_c^∞(U)`, then
`∫_U ∂ᵢψ = 0`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2,
Theorem 1 (Gauss–Green), for a compactly supported integrand. -/
theorem integral_partialDeriv_eq_zero {U : Set (E d)} {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ)
    (i : Fin d) : ∫ x in U, partialDeriv i ψ x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_fderiv_apply_eq_zero volume hψ.1 hψ.2.1 _
  · intro x hx
    have hx' : x ∉ Function.support (fderiv ℝ ψ) :=
      fun h => hx (hψ.2.2 (support_fderiv_subset ℝ h))
    simp [partialDeriv, Function.notMem_support.mp hx']

private theorem isTestFunctionOn_iterate {U : Set (E d)} {ψ : E d → ℝ}
    (hψ : IsTestFunctionOn U ψ) (i : Fin d) (k : ℕ) :
    IsTestFunctionOn U ((partialDeriv i)^[k] ψ) := by
  induction k with
  | zero => simpa using hψ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isTestFunctionOn_partialDeriv ih i

private theorem isTestFunctionOn_foldr {U : Set (E d)} (α : Fin d → ℕ) (l : List (Fin d))
    {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ) :
    IsTestFunctionOn U (l.foldr (fun i ψ => (partialDeriv i)^[α i] ψ) ψ) := by
  induction l with
  | nil => simpa using hψ
  | cons j l ih => exact isTestFunctionOn_iterate ih j (α j)

private theorem exists_foldr_eq_partialDeriv {U : Set (E d)} (α : Fin d → ℕ) (l : List (Fin d))
    (hl : ∃ i ∈ l, α i ≠ 0) {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ) :
    ∃ j χ, IsTestFunctionOn U χ ∧
      l.foldr (fun i ψ => (partialDeriv i)^[α i] ψ) ψ = partialDeriv j χ := by
  induction l with
  | nil => simp at hl
  | cons j l ih =>
    rcases Nat.eq_zero_or_eq_succ_pred (α j) with hj | hj
    · have hl' : ∃ i ∈ l, α i ≠ 0 := by
        obtain ⟨i, hi, hαi⟩ := hl
        rcases List.mem_cons.mp hi with rfl | hi
        · exact absurd hj hαi
        · exact ⟨i, hi, hαi⟩
      obtain ⟨j', χ, hχ, heq⟩ := ih hl'
      refine ⟨j', χ, hχ, ?_⟩
      simp [List.foldr_cons, hj, heq]
    · refine ⟨j, (partialDeriv j)^[α j - 1]
        (l.foldr (fun i ψ => (partialDeriv i)^[α i] ψ) ψ),
        isTestFunctionOn_iterate (isTestFunctionOn_foldr α l hψ) j _, ?_⟩
      rw [List.foldr_cons, hj, Function.iterate_succ_apply']
      rfl

/-- **Weak derivatives of a constant.** On every set `Ω`, the constant function `c` has weak
derivative `D^α c = c` for `α = 0` and `D^α c = 0` for every other multi-index `α`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.2.1,
definition of the weak derivative. -/
theorem isWeakMixedDerivOn_const (Ω : Set (E d)) (α : Fin d → ℕ) (c : ℝ) :
    IsWeakMixedDerivOn Ω α (fun _ => c) (fun _ => if α = 0 then c else 0) := by
  refine ⟨(locallyIntegrable_const c).locallyIntegrableOn Ω,
    (locallyIntegrable_const _).locallyIntegrableOn Ω, fun ψ hψ => ?_⟩
  by_cases hα : α = 0
  · subst hα
    have : mixedDeriv (0 : Fin d → ℕ) ψ = ψ := by
      simp only [mixedDeriv, Pi.zero_apply, Function.iterate_zero, id]
      induction List.finRange d with
      | nil => rfl
      | cons j l ih => simp
    simp [this]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := Function.ne_iff.mp hα
    obtain ⟨j, χ, hχ, heq⟩ :=
      exists_foldr_eq_partialDeriv (U := Ω) α (List.finRange d) ⟨i, List.mem_finRange i, hi⟩ hψ
    have hmix : mixedDeriv α ψ = partialDeriv j χ := heq
    simp [hα, hmix, integral_const_mul, integral_partialDeriv_eq_zero hχ j]

/-- **The zero function lies in `H¹₀`.** For every set `Ω`, `0 ∈ H¹₀(Ω)`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3, §3.6
(`H¹₀` as the closure of `C_c^∞`). -/
theorem memH10On_zero (Ω : Set (E d)) : MemH10On Ω (fun _ => 0) := by
  refine ⟨MemLp.zero, fun _ _ => 0, fun i => ⟨MemLp.zero, fun ψ _ => by simp⟩,
    fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, fun i => ?_⟩
  · refine (tendsto_congr fun k => ?_).2 tendsto_const_nhds
    simp
  · have h0 : partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := by
      funext x
      simp [partialDeriv]
    refine (tendsto_congr fun k => ?_).2 tendsto_const_nhds
    simp [h0]

/-- **Constants in time-dependent Sobolev classes.** If `Ω` has finite measure, the constant
function `c` lies in `L^p(0, T; H^k(Ω))` for every `p`, `k` and `T`, with derivative family
`D α = c` for `α = 0` and `D α = 0` otherwise.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.9.2 (spaces
`L^p(0, T; X)`). -/
theorem memLpSobolevOn_const {Ω : Set (E d)} (hΩ : volume Ω ≠ ⊤) (p : ℝ≥0∞) (k : ℕ) (T c : ℝ) :
    MemLpSobolevOn p k Ω T (fun _ _ => c) (fun α _ _ => if α = 0 then c else 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine ⟨by funext t x; simp, fun α _ => ⟨aestronglyMeasurable_const, memLp_const _⟩,
    ae_of_all _ fun t α _ => ⟨memLp_const _, isWeakMixedDerivOn_const Ω α c⟩⟩

/-- **The zero function has zero trace.** For every set `Ω`, the zero function on `Ω` has the
zero function as its boundary trace.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 5.5, Theorem 1
(traces). -/
theorem isTraceOn_zero (Ω : Set (E d)) : IsTraceOn Ω (fun _ => 0) (fun _ => 0) := by
  have h0 : ∀ i : Fin d, partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := fun i => by
    funext x
    simp [partialDeriv]
  refine ⟨MemLp.zero, fun _ _ => 0, ⟨MemLp.zero, fun i => ⟨MemLp.zero, ?_⟩⟩, fun _ _ => 0,
    fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_, fun i => ?_, ?_⟩
  · simpa using isWeakMixedDerivOn_const Ω (Pi.single i 1) 0
  · refine (tendsto_congr fun k => ?_).2 tendsto_const_nhds
    simp
  · refine (tendsto_congr fun k => ?_).2 tendsto_const_nhds
    simp [h0]
  · refine (tendsto_congr fun k => ?_).2 tendsto_const_nhds
    simp

/-- **A time-independent function has weak time derivative zero.** If `φ t = φc` for every `t`,
then `w = 0` is a weak time derivative of `φ` in `L^p(0, T; V*)` for every class `V`, every
`p` and every `T`.

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (time derivative `∂ₜφ`
tested against `ζ`). -/
theorem isDualTimeDeriv_const (Ω : Set (E d)) (T : ℝ) (V : (E d → ℝ) → Prop) (p : ℝ≥0∞)
    (φc : E d → ℝ) : IsDualTimeDeriv Ω T V p (fun _ => φc) (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⟨integrableOn_const measure_Ioo_lt_top.ne, integrableOn_zero⟩,
    ⟨0, MemLp.zero, ?_⟩, ?_⟩
  · exact ae_of_all _ fun t => ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ _ => by simp⟩
  · intro ζ _ θ hθ hθc hθT
    have hzero : ∫ t in Ioo 0 T, deriv θ t = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simpa [fderiv_apply_one_eq_deriv] using
          integral_fderiv_apply_eq_zero volume hθ hθc (1 : ℝ)
      · intro t ht
        have ht' : t ∉ Function.support (fderiv ℝ θ) :=
          fun h => ht (hθT (support_fderiv_subset ℝ h))
        rw [← fderiv_apply_one_eq_deriv, Function.notMem_support.mp ht']
        rfl
    simp [integral_mul_const, hzero]

end Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
