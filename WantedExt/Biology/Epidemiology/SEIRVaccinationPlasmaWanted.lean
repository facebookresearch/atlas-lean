/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Optimal vaccination and plasma transfusion in a controlled SEIR model

Couras, Area, Nieto, Silva and Torres introduce two time-varying controls into
the SEIR compartmental model: a vaccination rate `u(t) ∈ [0, u_max]` moving
susceptibles directly to the removed class, and a plasma-transfusion rate
`p(t) ∈ [0, p_max]`, where a recovered donor's plasma cures an infective
(interaction term `p r i`). The combined system is

  `ṡ = -β s i - u s`,  `ė = β s i - γ e`,  `i̇ = γ e - μ i - p r i`,
  `ṙ = μ i + p r i + u s`,

with the vaccination-only and plasma-only systems as the cases `p ≡ 0` and
`u ≡ 0`. Admissible controls are bounded measurable functions on `[0, T]`
(the source's `Ω`, with `u_max ≤ 1` and `p_max ≤ 1`).

The source poses five optimal control problems `(OC₁)–(OC₅)` maximizing
`L²` objectives over these systems. For the vaccination problem `(OC₁)`,
maximizing `J₁ = ∫₀ᵀ (-i - u²)` (equivalently minimizing `∫₀ᵀ (i + u²)`),
its theorem gives existence of an optimal solution and the Pontryagin
projection formula

  `u* = min {max {0, (λ₄ - λ₁) s / 2}, u_max}`,

with the stated adjoint system and transversality `λᵢ(T) = 0` (hence
`λ₄ ≡ 0`). The source asserts the same argument extends to the other
problems; with the unit weight on `p²` (the source's `J₃` and `J₅`), the
plasma control is `p* = min {max {0, (λ₄ - λ₃) r i / 2}, p_max}`,
from `H = -i - u² - p² + λ ⬝ f`, with the `p` terms in the adjoints.

Recorded here: existence of an optimal solution and the projection-formula
characterization of every optimal control for the vaccination-only problem
`(OC₁)`, the plasma-only problem `(OC₃)`, and the combined problem `(OC₅)`.
The adjoint equations are stated in integral (absolutely continuous) form,
and the state equations in integral (Carathéodory) form, since admissible
controls are only bounded measurable. The projection formulas hold almost
everywhere on `[0, T]` (with respect to Lebesgue measure restricted to
`[0, T]`), as the source's Pontryagin maximality condition holds only almost
everywhere: controls that differ on a null set give the same trajectory and
cost, so pointwise equality is false whenever the bound is positive. The
adjoint terminal conditions, the
integral equations and `λ₄ ≡ 0` stay pointwise, since the states and adjoints
are continuous. The control bounds are `0 ≤ u_max, p_max ≤ 1`, as in the
source, so the zero-bound problems are included. Not stated here: the
`r`-rewarding variants `(OC₂)` and `(OC₄)`, and the numerical observation
that the optimal plasma rate peaks later than the optimal vaccination rate.

Sources: J. Couras, I. Area, J. J. Nieto, C. J. Silva, D. F. M. Torres,
"Optimal Control of Vaccination and Plasma Transfusion with Potential
Usefulness for Covid-19", Infosys Science Foundation Series (2021) 509–525,
`https://doi.org/10.1007/978-981-16-2450-6_23`, Section 2 (controlled SEIR
systems) and Section 3 (optimal control problems and the Pontryagin-principle
theorem); J. Couras, I. Area, J. J. Nieto, C. J. Silva, D. F. M. Torres, arXiv:2010.04146
(2020), `https://doi.org/10.48550/arXiv.2010.04146`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEIRVaccinationPlasmaWanted

open MeasureTheory

/-- A scalar control is admissible with bound `cmax` on `[0, T]`: measurable on `ℝ`
and valued in `[0, cmax]` on `[0, T]`. This is one factor of the source's `Ω`.
Couras et al. take `L^∞(0, T)` controls with `0 ≤ u ≤ u_max ≤ 1` and `0 ≤ p ≤ p_max ≤ 1`,
rates `β, γ, μ > 0` and nonnegative initial fractions summing to `1`. -/
def IsAdmissible (u : ℝ → ℝ) (cmax T : ℝ) : Prop :=
  Measurable u ∧ ∀ t ∈ Set.Icc 0 T, u t ∈ Set.Icc 0 cmax

/-- A state trajectory follows the controlled SEIR dynamics with vaccination
rate `u` and plasma-transfusion rate `p` on `[0, T]`, in integral form:
continuous compartments satisfying `ṡ = -βsi - us`, `ė = βsi - γe`,
`i̇ = γe - μi - pri`, `ṙ = μi + pri + us`. The single-control systems are
`p ≡ 0` (vaccination only) and `u ≡ 0` (plasma only). -/
def IsControlledSEIR (β γ μ T : ℝ) (u p s e i r : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 T) ∧ ContinuousOn e (Set.Icc 0 T) ∧
    ContinuousOn i (Set.Icc 0 T) ∧ ContinuousOn r (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      s t = s 0 + ∫ τ in (0 : ℝ)..t, (-β * s τ * i τ - u τ * s τ) ∧
      e t = e 0 + ∫ τ in (0 : ℝ)..t, (β * s τ * i τ - γ * e τ) ∧
      i t = i 0 + ∫ τ in (0 : ℝ)..t, (γ * e τ - μ * i τ - p τ * r τ * i τ) ∧
      r t = r 0 + ∫ τ in (0 : ℝ)..t, (μ * i τ + p τ * r τ * i τ + u τ * s τ)

/-- The vaccination-only objective `J₁ = ∫₀ᵀ (-i - u²)`, maximized in `(OC₁)`
(equivalently, `∫₀ᵀ (i + u²)` is minimized). -/
noncomputable def costVacc (i u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-i t - u t ^ 2)

/-- The plasma-only objective `J₃ = ∫₀ᵀ (-i - p²)`, maximized in `(OC₃)`. -/
noncomputable def costPlasma (i p : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-i t - p t ^ 2)

/-- The combined objective `J₅ = ∫₀ᵀ (-i - u² - p²)`, maximized in `(OC₅)`. -/
noncomputable def costBoth (i u p : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-i t - u t ^ 2 - p t ^ 2)

/-- Optimality for the vaccination-only problem `(OC₁)`: an admissible
vaccination rate with its state trajectory from the given initial data,
maximizing `J₁` over all such pairs.
Couras et al. take `L^∞(0, T)` controls with `0 ≤ u ≤ u_max ≤ 1` and `0 ≤ p ≤ p_max ≤ 1`,
rates `β, γ, μ > 0` and nonnegative initial fractions summing to `1`. -/
def IsOptimalVacc (β γ μ umax T s0 e0 i0 r0 : ℝ) (u s e i r : ℝ → ℝ) : Prop :=
  IsAdmissible u umax T ∧
    IsControlledSEIR β γ μ T u (fun _ => (0 : ℝ)) s e i r ∧
    s 0 = s0 ∧ e 0 = e0 ∧ i 0 = i0 ∧ r 0 = r0 ∧
    ∀ u' s' e' i' r' : ℝ → ℝ, IsAdmissible u' umax T →
      IsControlledSEIR β γ μ T u' (fun _ => (0 : ℝ)) s' e' i' r' →
      s' 0 = s0 → e' 0 = e0 → i' 0 = i0 → r' 0 = r0 →
      costVacc i' u' T ≤ costVacc i u T

/-- Optimality for the plasma-only problem `(OC₃)`: an admissible
plasma-transfusion rate with its state trajectory from the given initial
data, maximizing `J₃` over all such pairs.
Couras et al. take `L^∞(0, T)` controls with `0 ≤ u ≤ u_max ≤ 1` and `0 ≤ p ≤ p_max ≤ 1`,
rates `β, γ, μ > 0` and nonnegative initial fractions summing to `1`. -/
def IsOptimalPlasma (β γ μ pmax T s0 e0 i0 r0 : ℝ) (p s e i r : ℝ → ℝ) : Prop :=
  IsAdmissible p pmax T ∧
    IsControlledSEIR β γ μ T (fun _ => (0 : ℝ)) p s e i r ∧
    s 0 = s0 ∧ e 0 = e0 ∧ i 0 = i0 ∧ r 0 = r0 ∧
    ∀ p' s' e' i' r' : ℝ → ℝ, IsAdmissible p' pmax T →
      IsControlledSEIR β γ μ T (fun _ => (0 : ℝ)) p' s' e' i' r' →
      s' 0 = s0 → e' 0 = e0 → i' 0 = i0 → r' 0 = r0 →
      costPlasma i' p' T ≤ costPlasma i p T

/-- Optimality for the combined problem `(OC₅)`: admissible vaccination and
plasma-transfusion rates with their state trajectory from the given initial
data, maximizing `J₅` over all such triples.
Couras et al. take `L^∞(0, T)` controls with `0 ≤ u ≤ u_max ≤ 1` and `0 ≤ p ≤ p_max ≤ 1`,
rates `β, γ, μ > 0` and nonnegative initial fractions summing to `1`. -/
def IsOptimalBoth (β γ μ umax pmax T s0 e0 i0 r0 : ℝ)
    (u p s e i r : ℝ → ℝ) : Prop :=
  IsAdmissible u umax T ∧ IsAdmissible p pmax T ∧
    IsControlledSEIR β γ μ T u p s e i r ∧
    s 0 = s0 ∧ e 0 = e0 ∧ i 0 = i0 ∧ r 0 = r0 ∧
    ∀ u' p' s' e' i' r' : ℝ → ℝ, IsAdmissible u' umax T →
      IsAdmissible p' pmax T → IsControlledSEIR β γ μ T u' p' s' e' i' r' →
      s' 0 = s0 → e' 0 = e0 → i' 0 = i0 → r' 0 = r0 →
      costBoth i' u' p' T ≤ costBoth i u p T

/-- The adjoint system of the vaccination-only problem in integral form, with
transversality `λᵢ(T) = 0`: `λ̇₁ = -λ₁(-βi - u) - λ₂βi - λ₄u`,
`λ̇₂ = γ(λ₂ - λ₃)`, `λ̇₃ = 1 + βs(λ₁ - λ₂) + μ(λ₃ - λ₄)`, `λ̇₄ = 0`. -/
def IsAdjointVacc (β γ μ T : ℝ) (u s i : ℝ → ℝ)
    (l1 l2 l3 l4 : ℝ → ℝ) : Prop :=
  ContinuousOn l1 (Set.Icc 0 T) ∧ ContinuousOn l2 (Set.Icc 0 T) ∧
    ContinuousOn l3 (Set.Icc 0 T) ∧ ContinuousOn l4 (Set.Icc 0 T) ∧
    l1 T = 0 ∧ l2 T = 0 ∧ l3 T = 0 ∧ l4 T = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      l1 t = l1 T - ∫ τ in t..T, (-l1 τ * (-β * i τ - u τ) - l2 τ * β * i τ -
        l4 τ * u τ) ∧
      l2 t = l2 T - ∫ τ in t..T, (γ * (l2 τ - l3 τ)) ∧
      l3 t = l3 T - ∫ τ in t..T, (1 + β * s τ * (l1 τ - l2 τ) +
        μ * (l3 τ - l4 τ)) ∧
      l4 t = l4 T - ∫ _τ in t..T, (0 : ℝ)

/-- The adjoint system of the plasma-only problem in integral form, with
transversality `λᵢ(T) = 0`: `λ̇₁ = βi(λ₁ - λ₂)`, `λ̇₂ = γ(λ₂ - λ₃)`,
`λ̇₃ = 1 + βs(λ₁ - λ₂) + (μ + pr)(λ₃ - λ₄)`,
`λ̇₄ = pi(λ₃ - λ₄)`. The `p` terms come from
`H = -i - p² + λ ⬝ f`; the source prints no plasma adjoint system. -/
def IsAdjointPlasma (β γ μ T : ℝ) (p s i r : ℝ → ℝ)
    (l1 l2 l3 l4 : ℝ → ℝ) : Prop :=
  ContinuousOn l1 (Set.Icc 0 T) ∧ ContinuousOn l2 (Set.Icc 0 T) ∧
    ContinuousOn l3 (Set.Icc 0 T) ∧ ContinuousOn l4 (Set.Icc 0 T) ∧
    l1 T = 0 ∧ l2 T = 0 ∧ l3 T = 0 ∧ l4 T = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      l1 t = l1 T - ∫ τ in t..T, (β * i τ * (l1 τ - l2 τ)) ∧
      l2 t = l2 T - ∫ τ in t..T, (γ * (l2 τ - l3 τ)) ∧
      l3 t = l3 T - ∫ τ in t..T, (1 + β * s τ * (l1 τ - l2 τ) +
        (μ + p τ * r τ) * (l3 τ - l4 τ)) ∧
      l4 t = l4 T - ∫ τ in t..T, (p τ * i τ * (l3 τ - l4 τ))

/-- The adjoint system of the combined problem in integral form, with
transversality `λᵢ(T) = 0`: `λ̇₁ = -λ₁(-βi - u) - λ₂βi - λ₄u`,
`λ̇₂ = γ(λ₂ - λ₃)`,
`λ̇₃ = 1 + βs(λ₁ - λ₂) + (μ + pr)(λ₃ - λ₄)`,
`λ̇₄ = pi(λ₃ - λ₄)`. The `p` terms come from
`H = -i - u² - p² + λ ⬝ f`; the source prints no combined adjoint system. -/
def IsAdjointBoth (β γ μ T : ℝ) (u p s i r : ℝ → ℝ)
    (l1 l2 l3 l4 : ℝ → ℝ) : Prop :=
  ContinuousOn l1 (Set.Icc 0 T) ∧ ContinuousOn l2 (Set.Icc 0 T) ∧
    ContinuousOn l3 (Set.Icc 0 T) ∧ ContinuousOn l4 (Set.Icc 0 T) ∧
    l1 T = 0 ∧ l2 T = 0 ∧ l3 T = 0 ∧ l4 T = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      l1 t = l1 T - ∫ τ in t..T, (-l1 τ * (-β * i τ - u τ) - l2 τ * β * i τ -
        l4 τ * u τ) ∧
      l2 t = l2 T - ∫ τ in t..T, (γ * (l2 τ - l3 τ)) ∧
      l3 t = l3 T - ∫ τ in t..T, (1 + β * s τ * (l1 τ - l2 τ) +
        (μ + p τ * r τ) * (l3 τ - l4 τ)) ∧
      l4 t = l4 T - ∫ τ in t..T, (p τ * i τ * (l3 τ - l4 τ))

/-- **Optimal vaccination and plasma transfusion in the SEIR model.** With horizon `T > 0`, positive
rates `β, γ, μ`, control bounds `0 ≤ u_max, p_max ≤ 1`, and nonnegative initial fractions summing to
`1`: the vaccination-only problem `(OC₁)` has an optimal solution, and every optimal vaccination
rate is `u* = min {max {0, (λ₄ - λ₁) s / 2}, u_max}` almost everywhere on `[0, T]` (hence
`min {max {0, -λ₁ s / 2}, u_max}` a.e. since `λ₄ ≡ 0`) for adjoints as in `IsAdjointVacc`; the
plasma-only problem `(OC₃)` has an optimal solution, and every optimal plasma-only rate is
`p* = min {max {0, (λ₄ - λ₃) r i / 2}, p_max}` almost everywhere for adjoints as in
`IsAdjointPlasma`; and the combined problem `(OC₅)` has an optimal solution, and every optimal
combined pair satisfies both projection formulas almost everywhere for adjoints as in
`IsAdjointBoth`. The formulas hold a.e. with respect to Lebesgue measure restricted to `[0, T]`, as
the source's maximality condition holds only almost everywhere; `λ₄ ≡ 0` is pointwise.

Source: Couras, Area, Nieto, Silva and Torres, Section 3, the Pontryagin-principle theorem for
`(OC₁)` and its stated extension to `(OC₃)` and `(OC₅)`; the plasma switching function
`(λ₄ - λ₃) r i` follows from `H = -i - u² - p² + λ ⬝ f`. -/
theorem_wanted optimal_vaccination_plasma (β γ μ umax pmax T s0 e0 i0 r0 : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (humax : 0 ≤ umax) (humax1 : umax ≤ 1) (hpmax : 0 ≤ pmax) (hpmax1 : pmax ≤ 1)
    (hT : 0 < T)
    (hs0 : 0 ≤ s0) (he0 : 0 ≤ e0) (hi0 : 0 ≤ i0) (hr0 : 0 ≤ r0)
    (hsum : s0 + e0 + i0 + r0 = 1) :
    (∃ u s e i r : ℝ → ℝ, IsOptimalVacc β γ μ umax T s0 e0 i0 r0 u s e i r) ∧
    (∀ u s e i r : ℝ → ℝ,
      IsOptimalVacc β γ μ umax T s0 e0 i0 r0 u s e i r →
      ∃ l1 l2 l3 l4 : ℝ → ℝ, IsAdjointVacc β γ μ T u s i l1 l2 l3 l4 ∧
        (∀ t ∈ Set.Icc 0 T, l4 t = 0) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          u t = min (max 0 ((l4 t - l1 t) * s t / 2)) umax) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          u t = min (max 0 (-l1 t * s t / 2)) umax)) ∧
    (∃ p s e i r : ℝ → ℝ,
      IsOptimalPlasma β γ μ pmax T s0 e0 i0 r0 p s e i r) ∧
    (∀ p s e i r : ℝ → ℝ,
      IsOptimalPlasma β γ μ pmax T s0 e0 i0 r0 p s e i r →
      ∃ l1 l2 l3 l4 : ℝ → ℝ, IsAdjointPlasma β γ μ T p s i r l1 l2 l3 l4 ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          p t = min (max 0 ((l4 t - l3 t) * r t * i t / 2)) pmax)) ∧
    (∃ u p s e i r : ℝ → ℝ,
      IsOptimalBoth β γ μ umax pmax T s0 e0 i0 r0 u p s e i r) ∧
    (∀ u p s e i r : ℝ → ℝ,
      IsOptimalBoth β γ μ umax pmax T s0 e0 i0 r0 u p s e i r →
      ∃ l1 l2 l3 l4 : ℝ → ℝ, IsAdjointBoth β γ μ T u p s i r l1 l2 l3 l4 ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          u t = min (max 0 ((l4 t - l1 t) * s t / 2)) umax) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          p t = min (max 0 ((l4 t - l3 t) * r t * i t / 2)) pmax))

end WantedExt.Biology.Epidemiology.SEIRVaccinationPlasmaWanted
