/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Explicit infection profiles for the SIS model with recruitment

The free-boundary limits for convex risk functions have a contact interval
around the minimum, or concentrate at a boundary according to its slope.
-/

@[expose] public section

namespace WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted

open MeasureTheory Filter Topology
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
open scoped ContDiff ENNReal

/-- $\mu$ has the infection density $\rho(x) = (\Lambda - h(x) + d_S\, h''(x)) / \eta(x)$ on the
open interval $(a, b)$: $\rho$ is nonnegative and integrable on $(a, b)$, and $\mu(B)$ is
`ENNReal.ofReal` of $\int_B \rho(x)\, dx$ for every measurable $B \subseteq (a, b)$. -/
def HasInfectionDensity (a b Λ dS : ℝ) (h η : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  let ρ := fun x => (Λ - h x + dS * deriv (deriv h) x) / η x
  (∀ x ∈ Set.Ioo a b, 0 ≤ ρ x) ∧
    IntegrableOn ρ (Set.Ioo a b) ∧
    ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioo a b →
      μ B = ENNReal.ofReal (∫ x in B, ρ x)

/-- $u$ is $C^2$ on $[a, b]$ and satisfies $-d_S\, u''(x) = \Lambda - u(x)$ for every
$x \in (a, b)$. -/
def IsSusceptibleProfile (a b Λ dS : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc a b) ∧
    ∀ x ∈ Set.Ioo a b, -dS * deriv (deriv u) x = Λ - u x

/-- The left contact boundary equation
$\tanh(a / \sqrt{d_S}) = -\sqrt{d_S}\, h'(a) / (\Lambda - h(a))$, where $h'$ is the derivative
of $h$ within $[0, L]$, one-sided at the endpoints. -/
def LeftBoundaryEquation (L Λ dS a : ℝ) (h : ℝ → ℝ) : Prop :=
  Real.tanh (a / Real.sqrt dS) =
    -(Real.sqrt dS * derivWithin h (Set.Icc (0 : ℝ) L) a) / (Λ - h a)

/-- The right contact boundary equation
$\tanh((b - L) / \sqrt{d_S}) = -\sqrt{d_S}\, h'(b) / (\Lambda - h(b))$, where $h'$ is the
derivative of $h$ within $[0, L]$, one-sided at the endpoints. -/
def RightBoundaryEquation (L Λ dS b : ℝ) (h : ℝ → ℝ) : Prop :=
  Real.tanh ((b - L) / Real.sqrt dS) =
    -(Real.sqrt dS * derivWithin h (Set.Icc (0 : ℝ) L) b) / (Λ - h b)

/-- A contact-interval profile: $\hat S = h$ on $[a, b]$; $\mu$ has the infection density
$(\Lambda - h + d_S\, h'') / \eta$ on $(a, b)$ (`HasInfectionDensity`); on $[0, a) \cup (b, L]$,
$\hat S < h$ and $\mu$ vanishes. If $0 < a$, then $\hat S$ is $C^2$ on $[0, a]$ with
$-d_S\, \hat S'' = \Lambda - \hat S$ on $(0, a)$ and $\hat S'(0) = 0$; if $b < L$, then $\hat S$ is
$C^2$ on $[b, L]$ with $-d_S\, \hat S'' = \Lambda - \hat S$ on $(b, L)$ and $\hat S'(L) = 0$.
Endpoint derivatives are taken within $[0, L]$. -/
def HasContactIntervalProfile (L Λ dS a b : ℝ) (h η Ŝ : ℝ → ℝ)
    (μ : Measure ℝ) : Prop :=
  Set.EqOn Ŝ h (Set.Icc a b) ∧
    HasInfectionDensity a b Λ dS h η μ ∧
    (∀ x ∈ Set.Ico (0 : ℝ) a ∪ Set.Ioc b L, Ŝ x < h x) ∧
    μ (Set.Ico (0 : ℝ) a ∪ Set.Ioc b L) = 0 ∧
    (0 < a → IsSusceptibleProfile 0 a Λ dS Ŝ ∧
      derivWithin Ŝ (Set.Icc (0 : ℝ) L) 0 = 0) ∧
    (b < L → IsSusceptibleProfile b L Λ dS Ŝ ∧
      derivWithin Ŝ (Set.Icc (0 : ℝ) L) L = 0)

/-- $u$ is $C^2$ on $[0, L]$, satisfies $-d_S\, u''(x) = \Lambda - u(x)$ on $(0, L)$, is
positive on $[0, L]$, has $u'(n) = 0$ at the Neumann endpoint $n$ (derivative within
$[0, L]$), and touches $h$ at the contact endpoint: $u(e) = h(e)$. -/
def IsBoundaryProfile (L Λ dS e n : ℝ) (h u : ℝ → ℝ) : Prop :=
  IsSusceptibleProfile 0 L Λ dS u ∧
    (∀ x ∈ Set.Icc (0 : ℝ) L, 0 < u x) ∧
    derivWithin u (Set.Icc (0 : ℝ) L) n = 0 ∧ u e = h e

/-- **Explicit infection profiles of the SIS model with recruitment.**
For the endemic-equilibrium subsequential limits in
`SISRecruitmentFreeBoundaryWanted.exists_freeBoundary_limit`, assume the risk
function is `C²` and constant recruitment exceeds it on the habitat.

Write `h'` for the derivative of `h` within `[0, L]` and `Θ` for the
high-risk set. The seven conclusions are:
* (i) if `-dS * h'' ≤ Λ - h` on `(0, L)`, `0 ≤ h' 0` and `h' L ≤ 0`, then `Ŝ = h`
  on `[0, L]` and `μ` has the infection density on `(0, L)`;
* (ii) if `h'` is nondecreasing on `[0, L]` and `Θ = {τ₀}` with `0 < τ₀ < L`, then
  the two boundary equations have unique roots `0 < τ₁ < τ₀ < τ₂ < L`, and the
  profile is a contact-interval profile on `[τ₁, τ₂]`;
* (iii) if `h'` is nondecreasing, `Θ = {L}` and
  `tanh (L / √dS) ≤ -(√dS * h' L) / (Λ - h L)`, then `Ŝ` is the unique boundary
  profile with contact at `L` and Neumann condition at `0`, `μ [0, L) = 0`, and
  `μ {L} = (Λ * L - ∫ Ŝ) / η L > 0`;
* (iv) if `h'` is nondecreasing, `Θ = {L}` and
  `-(√dS * h' L) / (Λ - h L) < tanh (L / √dS)`, then the left boundary equation has
  a unique root `τ₁ ∈ (0, L)`, and the profile is a contact-interval profile on
  `[τ₁, L]`;
* (v) if `h'` is nondecreasing, `Θ = {0}` and
  `tanh (L / √dS) ≤ (√dS * h' 0) / (Λ - h 0)`, then `Ŝ` is the unique boundary
  profile with contact at `0` and Neumann condition at `L`, `μ (0, L] = 0`, and
  `μ {0} = (Λ * L - ∫ Ŝ) / η 0 > 0`;
* (vi) if `h'` is nondecreasing, `Θ = {0}` and
  `(√dS * h' 0) / (Λ - h 0) < tanh (L / √dS)`, then the right boundary equation has
  a unique root `τ₂ ∈ (0, L)`, and the profile is a contact-interval profile on
  `[0, τ₂]`;
* (vii) if `Θ = [ϱ₁, ϱ₂]` with `0 < ϱ₁ < ϱ₂ < L` and `h'` nondecreasing on
  `[0, ϱ₁]` and on `[ϱ₂, L]`, then the boundary equations have unique roots
  `τ₁ ∈ (0, ϱ₁)` and `τ₂ ∈ (ϱ₂, L)`, and the profile is a contact-interval profile
  on `[τ₁, τ₂]`. Boundary uniqueness concerns the displayed equations;
profile uniqueness means equality on the habitat, since functions are
represented on all of `ℝ`.

The hypotheses retain the prerequisite's finite measure, weak equation,
convergence, contact support, positive infection mass, and obstacle bounds.
Density statements apply to Borel subsets of open contact intervals.
Endpoint derivatives use `derivWithin` on the closed habitat, as in the
prerequisite.

Source: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, Novel spatial profiles of
some diffusive SIS epidemic models, J. Math. Biol. 87, 81 (2023),
https://doi.org/10.1007/s00285-023-02013-4; preprint arXiv:2301.01012v1, under the title
"Novel Spatial Profiles of Population Distribution of Two Diffusive SIS Epidemic Models with
Mass Action Infection Mechanism and Small Movement Rate for the Infected Individuals".
Journal version: Theorem 2.3 (i)-(iii), equations (2.9)-(2.21) (equations (2.15)-(2.27) in the
arXiv preprint). The interior singleton notation in the source is interpreted as a density
according to the weak formulation of Theorem 2.2. The source does not prove that the boundary
masses are positive. -/
theorem_wanted explicit_infection_profiles
    (L Λ dS : ℝ) (hL : 0 < L) (hΛ : 0 < Λ) (hdS : 0 < dS)
    (β γ η : ℝ → ℝ)
    (hβpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < γ x)
    (hηpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < η x)
    (hβhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r β (Set.Icc (0 : ℝ) L))
    (hγhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r γ (Set.Icc (0 : ℝ) L))
    (hηhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r η (Set.Icc (0 : ℝ) L))
    (hΛh : ∀ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x < Λ)
    (hC2 : ContDiffOn ℝ 2 (riskFunction β γ η) (Set.Icc (0 : ℝ) L))
    (hmin : ℝ)
    (hxmin : ∃ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x = hmin)
    (hmin_le : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ riskFunction β γ η x)
    (dI : ℕ → ℝ) (S I : ℕ → ℝ → ℝ)
    (hdIpos : ∀ n, 0 < dI n) (hdIlim : Tendsto dI atTop (𝓝 0))
    (hEE : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Ŝ : ℝ → ℝ) (μ : Measure ℝ)
    (hμfinite : IsFiniteMeasure μ)
    (hμsupport : μ ((Set.Icc (0 : ℝ) L)ᶜ) = 0)
    (hW12 : MemW12 L Ŝ)
    (hweak : IsWeakFreeBoundarySolution L dS Λ Ŝ η μ)
    (hSlim : TendstoUniformlyOn (fun n => S (φ n)) Ŝ atTop (Set.Icc (0 : ℝ) L))
    (hIlim : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc (0 : ℝ) L) →
      Tendsto (fun n => ∫ x in Set.Ioo (0 : ℝ) L, I (φ n) x * ζ x) atTop
        (𝓝 (∫ x in Set.Icc (0 : ℝ) L, ζ x ∂μ)))
    (hμcontact : μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x ≠ riskFunction β γ η x} = 0)
    (hμpos : 0 < μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x = riskFunction β γ η x})
    (hScont : ContinuousOn Ŝ (Set.Icc (0 : ℝ) L))
    (hSbounds : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ Ŝ x ∧ Ŝ x ≤ riskFunction β γ η x)
    (hhighRisk : highRiskSet β γ η L hmin ⊆ {x | Ŝ x = riskFunction β γ η x})
    (hgap : ∀ x1 x2 : ℝ, x1 ∈ highRiskSet β γ η L hmin →
      x2 ∈ highRiskSet β γ η L hmin → x1 < x2 →
      (Set.Ioo x1 x2 ∩ highRiskSet β γ η L hmin = ∅) →
      ∀ x ∈ Set.Ioo x1 x2, hmin < Ŝ x) :
    let h := riskFunction β γ η
    let h' := derivWithin h (Set.Icc (0 : ℝ) L)
    (∀ (hineq : ∀ x ∈ Set.Ioo (0 : ℝ) L,
        -dS * deriv (deriv h) x ≤ Λ - h x)
      (hleft : 0 ≤ h' 0) (hright : h' L ≤ 0),
      Set.EqOn Ŝ h (Set.Icc (0 : ℝ) L) ∧ HasInfectionDensity 0 L Λ dS h η μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L)) (τ₀ : ℝ)
      (hΘ : highRiskSet β γ η L hmin = {τ₀}) (hτ₀ : τ₀ ∈ Set.Ioo (0 : ℝ) L),
      ∃ τ₁ τ₂ : ℝ, (0 < τ₁ ∧ τ₁ < τ₀ ∧ τ₀ < τ₂ ∧ τ₂ < L) ∧
        LeftBoundaryEquation L Λ dS τ₁ h ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ a : ℝ, 0 < a → a < τ₀ → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        (∀ b : ℝ, τ₀ < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS τ₁ τ₂ h η Ŝ μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {L})
      (hthreshold : Real.tanh (L / Real.sqrt dS) ≤
        -(Real.sqrt dS * h' L) / (Λ - h L)),
      IsBoundaryProfile L Λ dS L 0 h Ŝ ∧
        (∀ u : ℝ → ℝ, IsBoundaryProfile L Λ dS L 0 h u →
          Set.EqOn u Ŝ (Set.Icc (0 : ℝ) L)) ∧
        μ (Set.Ico (0 : ℝ) L) = 0 ∧
        0 < (Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η L ∧
        μ {L} = ENNReal.ofReal ((Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η L)) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {L})
      (hthreshold : -(Real.sqrt dS * h' L) / (Λ - h L) <
        Real.tanh (L / Real.sqrt dS)),
      ∃ τ₁ : ℝ, (0 < τ₁ ∧ τ₁ < L) ∧ LeftBoundaryEquation L Λ dS τ₁ h ∧
        (∀ a : ℝ, 0 < a → a < L → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        HasContactIntervalProfile L Λ dS τ₁ L h η Ŝ μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {0})
      (hthreshold : Real.tanh (L / Real.sqrt dS) ≤
        (Real.sqrt dS * h' 0) / (Λ - h 0)),
      IsBoundaryProfile L Λ dS 0 L h Ŝ ∧
        (∀ u : ℝ → ℝ, IsBoundaryProfile L Λ dS 0 L h u →
          Set.EqOn u Ŝ (Set.Icc (0 : ℝ) L)) ∧
        μ (Set.Ioc (0 : ℝ) L) = 0 ∧
        0 < (Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η 0 ∧
        μ {0} = ENNReal.ofReal ((Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η 0)) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {0})
      (hthreshold : (Real.sqrt dS * h' 0) / (Λ - h 0) <
        Real.tanh (L / Real.sqrt dS)),
      ∃ τ₂ : ℝ, (0 < τ₂ ∧ τ₂ < L) ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ b : ℝ, 0 < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS 0 τ₂ h η Ŝ μ) ∧
    (∀ (ϱ₁ ϱ₂ : ℝ) (hϱ : 0 < ϱ₁ ∧ ϱ₁ < ϱ₂ ∧ ϱ₂ < L)
      (hΘ : highRiskSet β γ η L hmin = Set.Icc ϱ₁ ϱ₂)
      (hleftMono : MonotoneOn h' (Set.Icc (0 : ℝ) ϱ₁))
      (hrightMono : MonotoneOn h' (Set.Icc ϱ₂ L)),
      ∃ τ₁ τ₂ : ℝ, (0 < τ₁ ∧ τ₁ < ϱ₁ ∧ ϱ₂ < τ₂ ∧ τ₂ < L) ∧
        LeftBoundaryEquation L Λ dS τ₁ h ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ a : ℝ, 0 < a → a < ϱ₁ → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        (∀ b : ℝ, ϱ₂ < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS τ₁ τ₂ h η Ŝ μ)

end WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted
