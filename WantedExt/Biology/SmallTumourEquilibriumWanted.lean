/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace WantedExt.Biology.SmallTumourEquilibriumWanted

open MeasureTheory Set
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Divergence in Euclidean coordinates, evaluated only on differentiable fluxes below. -/
noncomputable def fluxDivergence {d : ℕ} (F : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

/-- A bounded, nonempty connected domain with a smooth boundary and outward unit normal.
Local defining functions are negative inside the domain. -/
def RegularDomain {d : ℕ} (Ω : Set (Space d)) (ν : Space d → Space d) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      ∃ ρ : Space d → ℝ, ContDiffOn ℝ 3 ρ U ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
        Ω ∩ U = {y ∈ U | ρ y < 0} ∧ ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- Responses are nonnegative and nondecreasing on the biological mass half-line and `C²`
only near zero. Derivatives at zero are right derivatives. -/
def Responses (f g ψ : ℝ → ℝ) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ [f, g, ψ], ContDiffOn ℝ 2 h (Icc 0 ε)) ∧
    (∀ h ∈ [f, g, ψ], MonotoneOn h (Ici 0) ∧ ∀ μ ∈ Ici 0, 0 ≤ h μ) ∧
    f 0 = 0 ∧ g 0 = 0 ∧ ψ 0 = 0 ∧ derivWithin ψ (Ici 0) 0 = 0

/-- Spatial coefficients and kinetic parameters of the stationary immune model. -/
structure ImmuneModel (d : ℕ) where
  Ω : Set (Space d)
  ν : Space d → Space d
  D : Space d → ℝ
  K : Space d → ℝ
  χ : Space d → ℝ
  θ : Space d → ℝ
  δ : Space d → ℝ
  S : Space d → ℝ
  S_r : Space d → ℝ
  σ : Space d → ℝ
  Φ : Space d → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  ψ : ℝ → ℝ
  γ : ℝ
  γ_r : ℝ
  k_r : ℝ
  k_c : ℝ
  τ : ℝ

/-- Explicit classical regularity, ellipticity, positivity, and nondegeneracy assumptions.
Continuity and interior witnesses exclude weights supported only on null sets. -/
def Admissible {d : ℕ} (m : ImmuneModel d) : Prop :=
  0 < d ∧ RegularDomain m.Ω m.ν ∧ Responses m.f m.g m.ψ ∧
    (∀ h ∈ [m.D, m.K, m.χ, m.θ, m.δ, m.S, m.S_r, m.σ],
      ContDiffOn ℝ 2 h (closure m.Ω)) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ x ∈ closure m.Ω, a ≤ m.D x ∧ a ≤ m.K x) ∧
    (∀ x ∈ m.Ω, 0 ≤ m.χ x ∧ 0 ≤ m.θ x ∧ 0 ≤ m.δ x ∧
      0 ≤ m.S x ∧ 0 ≤ m.S_r x) ∧
    (∃ x ∈ m.Ω, 0 < derivWithin m.g (Ici 0) 0 * m.S x) ∧
    (∃ x ∈ m.Ω, 0 < m.δ x) ∧
    0 < m.γ ∧ 0 < m.γ_r ∧ 0 ≤ m.k_r ∧ 0 ≤ m.k_c ∧ 0 < m.τ

/-- The fixed potential has the sign used in the stationary system and zero Neumann flux. -/
def IsPotential {d : ℕ} (m : ImmuneModel d) : Prop :=
  ContDiffOn ℝ 3 m.Φ (closure m.Ω) ∧
    (∀ x ∈ m.Ω, fluxDivergence (fun y => m.K y • gradient m.Φ y) x = m.σ x) ∧
    ∀ x ∈ frontier m.Ω, ⟪m.K x • gradientWithin m.Φ (closure m.Ω) x, m.ν x⟫ = 0

/-- Both stationary immune equations, the cytokine identity, Dirichlet conditions, and kill
constraint. The effector field is positive in the interior; cytokines and protumour cells
may vanish, since the hypotheses allow `ψ = 0`. -/
def Stationary {d : ℕ} (m : ImmuneModel d) (μ ℓ : ℝ)
    (C C_r : Space d → ℝ) (I : ℝ) : Prop :=
  ContDiffOn ℝ 2 C (closure m.Ω) ∧ ContDiffOn ℝ 2 C_r (closure m.Ω) ∧
    (∀ x ∈ m.Ω, 0 < C x ∧ 0 ≤ C_r x) ∧ 0 ≤ I ∧
    (∀ x ∈ frontier m.Ω, C x = 0 ∧ C_r x = 0) ∧
    (∀ x ∈ m.Ω,
      m.γ * C x + m.k_r * I * m.θ x * C x + m.k_c * C x * C_r x -
        m.f μ * fluxDivergence (fun y => (C y * m.χ y) • gradient m.Φ y) x -
        fluxDivergence (fun y => m.D y • gradient C y) x = m.g μ * m.S x) ∧
    (∀ x ∈ m.Ω,
      m.γ_r * C_r x -
        m.f μ * fluxDivergence (fun y => (C_r y * m.χ y) • gradient m.Φ y) x -
        fluxDivergence (fun y => m.D y • gradient C_r y) x =
          I * (m.S_r x + m.k_r * m.θ x * C x)) ∧
    I = m.ψ μ / m.τ ∧ IntegrableOn (fun x => m.δ x * C x) m.Ω ∧
    (∫ x in m.Ω, m.δ x * C x) = ℓ

/-- A linear growth-fragmentation operator on the size interval `(0, b)`. -/
structure GrowthFragmentation where
  b : ℝ
  V : ℝ → ℝ
  Q : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)

/-- Mass conservation on integrable size profiles in the domain of the division operator. -/
def MassConserving (A : GrowthFragmentation) : Prop :=
  ∀ u : ℝ → ℝ, IntegrableOn u (Ioo 0 A.b) →
    IntegrableOn (fun z => z * u z) (Ioo 0 A.b) →
    IntegrableOn (fun z => z * A.Q u z) (Ioo 0 A.b) →
    (∫ z in Ioo 0 A.b, z * A.Q u z) = 0

/-- The positive normalized principal eigenprofile, with a finite positive first moment.
The growth rate and profile are differentiable only in the interior; the profile is
right-continuous at zero. -/
def PrincipalEigenpair (A : GrowthFragmentation) (lambda : ℝ) (N : ℝ → ℝ) : Prop :=
  0 < A.b ∧ DifferentiableOn ℝ A.V (Ioo 0 A.b) ∧
    (∀ z ∈ Ioo 0 A.b, 0 ≤ A.V z) ∧ DifferentiableOn ℝ N (Ioo 0 A.b) ∧
    ContinuousWithinAt N (Ici 0) 0 ∧ N 0 = 0 ∧ (∀ z ∈ Ioo 0 A.b, 0 < N z) ∧
    IntegrableOn N (Ioo 0 A.b) ∧ (∫ z in Ioo 0 A.b, N z) = 1 ∧
    IntegrableOn (fun z => z * N z) (Ioo 0 A.b) ∧
    0 < (∫ z in Ioo 0 A.b, z * N z) ∧
    ∀ z ∈ Ioo 0 A.b, deriv (fun y => A.V y * N y) z - A.Q N z + lambda * N z = 0

/-- An equilibrium specialized to zero protumour growth enhancement (`b₁ = 0`): the size
profile has mass `μ`, solves the corresponding stationary tumour equation, and is coupled
to stationary immune fields. The physical potential is `φ = -f(μ) Φ`. -/
def EquilibriumPhase {d : ℕ} (m : ImmuneModel d) (A : GrowthFragmentation)
    (μ : ℝ) (n : ℝ → ℝ) (C C_r : Space d → ℝ) (I : ℝ) : Prop :=
  0 < μ ∧ DifferentiableOn ℝ n (Ioo 0 A.b) ∧ ContinuousWithinAt n (Ici 0) 0 ∧
    n 0 = 0 ∧ (∀ z ∈ Ioo 0 A.b, 0 < n z) ∧
    IntegrableOn (fun z => z * n z) (Ioo 0 A.b) ∧
    (∫ z in Ioo 0 A.b, z * n z) = μ ∧
    Stationary m μ (∫ x in m.Ω, m.δ x * C x) C C_r I ∧
    (∀ z ∈ Ioo 0 A.b, deriv (fun y => A.V y * n y) z - A.Q n z +
      n z * (∫ x in m.Ω, m.δ x * C x) = 0) ∧
    (∀ x ∈ m.Ω, -fluxDivergence
      (fun y => m.K y • gradient (fun w => -m.f μ * m.Φ w) y) x = m.f μ * m.σ x) ∧
    ∀ x ∈ frontier m.Ω,
      ⟪m.K x • gradientWithin (fun w => -m.f μ * m.Φ w) (closure m.Ω) x, m.ν x⟫ = 0

/-- Small-tumour equilibrium phases: a positive kill threshold admits a positive, increasing
mass branch and stationary immune fields. Mass uniqueness is local: among masses in
`(0, μStar)` with classical positive stationary fields. No uniqueness of the field tuple
is asserted. The response hypotheses alone do not imply global mass uniqueness.
For a mass-conserving growth-fragmentation operator with positive normalized principal
profile `N`, a principal eigenvalue below the threshold gives an equilibrium with size
profile `μ̄₁(lambda) N / ∫ z N` and mass `μ̄₁(lambda)`. This refinement uses `EquilibriumPhase`,
which is specialized to zero protumour growth enhancement (`b₁ = 0`).

This is a classical formulation with an explicit bounded connected domain, locally `C³`
boundary, `C²` spatial coefficients, responses `C²` only on some `[0, ε]` with `ε > 0`,
`C³` potential, and uniform positive diffusion. These regularity assumptions specify the
solution class; they are additional to the terse statement. Responses remain nonnegative
and nondecreasing on the entire nonnegative half-line, permitting the source's threshold
cytokine law with a kink at positive mass. Size profiles are differentiable on `(0, b)` and
right-continuous at zero; no finite derivative of the growth rate at zero is required,
so the source's Gompertz growth law is permitted. The positive radius `μStar` specifies
the neighbourhood of the small-tumour result. Nonzero activation and kill weights are
continuous and positive somewhere in the interior. The nonnegative, nonzero kill-weight
condition is needed by the source's proof although omitted from its Theorem 1.
At zero, response derivatives are taken within the nonnegative mass half-line.

Source: K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, "A size and space structured model of
tumor growth describes a key role for protumor immune cells in breaking equilibrium states
in tumorigenesis", PLoS ONE (2021), e0259291, equations (12), (21)–(23), Theorem 1,
https://doi.org/10.1371/journal.pone.0259291. -/
theorem_wanted smallTumour_equilibrium_exists (d : ℕ) (m : ImmuneModel d)
    (hm : Admissible m) (hΦ : IsPotential m) :
    ∃ ℓStar μStar : ℝ, 0 < ℓStar ∧ 0 < μStar ∧ ∃ μBar : ℝ → ℝ,
      StrictMonoOn μBar (Ioo 0 ℓStar) ∧
      (∀ ℓ ∈ Ioo 0 ℓStar, μBar ℓ ∈ Ioo 0 μStar ∧
        ∃ C C_r : Space d → ℝ, ∃ I : ℝ, Stationary m (μBar ℓ) ℓ C C_r I ∧
          ∀ μ ∈ Ioo 0 μStar,
            (∃ C' C_r' : Space d → ℝ, ∃ I' : ℝ, Stationary m μ ℓ C' C_r' I') →
            μ = μBar ℓ) ∧
      ∀ (A : GrowthFragmentation) (lambda : ℝ) (N : ℝ → ℝ),
        MassConserving A → PrincipalEigenpair A lambda N → lambda ∈ Ioo 0 ℓStar →
        ∃ C C_r : Space d → ℝ, ∃ I : ℝ, Stationary m (μBar lambda) lambda C C_r I ∧
          EquilibriumPhase m A (μBar lambda)
            (fun z => μBar lambda / (∫ y in Ioo 0 A.b, y * N y) * N z) C C_r I

end WantedExt.Biology.SmallTumourEquilibriumWanted
