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

/-- Divergence of a vector field on `ℝᵈ` in Euclidean coordinates: the trace of its derivative at
`x`. -/
noncomputable def fluxDivergence {d : ℕ} (F : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

/-- A bounded, nonempty connected domain with a locally `C³` boundary and outward unit normal: near
each boundary point, the domain is where a local defining function, `C³` with nonzero gradient
there, is negative, and the normal is that function's normalized gradient. -/
def RegularDomain {d : ℕ} (Ω : Set (Space d)) (ν : Space d → Space d) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      ∃ ρ : Space d → ℝ, ContDiffOn ℝ 3 ρ U ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
        Ω ∩ U = {y ∈ U | ρ y < 0} ∧ ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- The response functions `f`, `g`, `ψ` are nonnegative and nondecreasing on the biological mass
half-line `[0, ∞)`, vanish at zero, and are `C²` on some `[0, ε]` with `ε > 0`; moreover
`ψ'(0) = 0`. Derivatives at zero are right derivatives. -/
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

/-- Admissibility: `d > 0`; `(Ω, ν)` is a `RegularDomain`; `f`, `g`, `ψ` satisfy `Responses`; `D`,
`K`, `χ`, `θ`, `δ`, `S`, `S_r`, `σ` are `C²` on the closure of `Ω`; `D ≥ a` and `K ≥ a` there for
some `a > 0`; `χ`, `θ`, `δ`, `S`, `S_r` are nonnegative in `Ω`; `g'(0) S(x) > 0` and `δ(x') > 0` at
some interior points `x`, `x'` (with `g'(0)` a right derivative); `γ`, `γ_r`, `τ` are positive and
`k_r`, `k_c` nonnegative. Continuity and interior witnesses exclude weights supported only on null
sets. -/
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

/-- The fixed potential `Φ` is `C³` on the closure of `Ω`, solves `∇·(K∇Φ) = σ` in `Ω`, and has zero
Neumann flux `K∇Φ·ν = 0` on the boundary, the gradient there taken within the closure. This is the
sign used in the stationary system. -/
def IsPotential {d : ℕ} (m : ImmuneModel d) : Prop :=
  ContDiffOn ℝ 3 m.Φ (closure m.Ω) ∧
    (∀ x ∈ m.Ω, fluxDivergence (fun y => m.K y • gradient m.Φ y) x = m.σ x) ∧
    ∀ x ∈ frontier m.Ω, ⟪m.K x • gradientWithin m.Φ (closure m.Ω) x, m.ν x⟫ = 0

/-- Stationary immune fields at tumour mass `μ` and kill level `ℓ`: `C` and `C_r` are `C²` on the
closure of `Ω`, `C > 0` and `C_r ≥ 0` in `Ω`, `I ≥ 0`, `C = C_r = 0` on the boundary,
`γC + k_r I θ C + k_c C C_r - f(μ) ∇·(Cχ∇Φ) - ∇·(D∇C) = g(μ) S` and
`γ_r C_r - f(μ) ∇·(C_r χ∇Φ) - ∇·(D∇C_r) = I (S_r + k_r θ C)` in `Ω`, `I = ψ(μ)/τ`, and `δC` is
integrable on `Ω` with `∫_Ω δC = ℓ`. Cytokines and protumour cells may vanish, since the hypotheses
allow `ψ = 0`. -/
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

/-- Mass conservation of the division operator: `∫₀ᵇ z Q(u)(z) dz = 0` for every `u` such that `u`,
`z u` and `z Q(u)` are integrable on `(0, b)`. -/
def MassConserving (A : GrowthFragmentation) : Prop :=
  ∀ u : ℝ → ℝ, IntegrableOn u (Ioo 0 A.b) →
    IntegrableOn (fun z => z * u z) (Ioo 0 A.b) →
    IntegrableOn (fun z => z * A.Q u z) (Ioo 0 A.b) →
    (∫ z in Ioo 0 A.b, z * A.Q u z) = 0

/-- An eigenpair `(λ, N)` of the growth-fragmentation operator: `b > 0`; `V ≥ 0` on `(0, b)`; `V`
and `N` are differentiable on `(0, b)` and `∂_z(V N) - Q(N) + λ N = 0` there; `N > 0` on `(0, b)`,
`N(0) = 0`, and `N` is right-continuous at zero; `N` is integrable on `(0, b)` with `∫₀ᵇ N = 1`; and
`z N` is integrable with `∫₀ᵇ z N > 0`. -/
def PrincipalEigenpair (A : GrowthFragmentation) (lambda : ℝ) (N : ℝ → ℝ) : Prop :=
  0 < A.b ∧ DifferentiableOn ℝ A.V (Ioo 0 A.b) ∧
    (∀ z ∈ Ioo 0 A.b, 0 ≤ A.V z) ∧ DifferentiableOn ℝ N (Ioo 0 A.b) ∧
    ContinuousWithinAt N (Ici 0) 0 ∧ N 0 = 0 ∧ (∀ z ∈ Ioo 0 A.b, 0 < N z) ∧
    IntegrableOn N (Ioo 0 A.b) ∧ (∫ z in Ioo 0 A.b, N z) = 1 ∧
    IntegrableOn (fun z => z * N z) (Ioo 0 A.b) ∧
    0 < (∫ z in Ioo 0 A.b, z * N z) ∧
    ∀ z ∈ Ioo 0 A.b, deriv (fun y => A.V y * N y) z - A.Q N z + lambda * N z = 0

/-- An equilibrium specialized to zero protumour growth enhancement (`b₁ = 0`) at tumour mass
`μ > 0`: the size profile `n` is differentiable and positive on `(0, b)`, right-continuous at zero
with `n(0) = 0`, and `∫₀ᵇ z n = μ`; `(C, C_r, I)` are `Stationary` fields at mass `μ` and kill level
`∫_Ω δC`; `∂_z(V n) - Q(n) + n ∫_Ω δC = 0` on `(0, b)`; and the physical potential `φ = -f(μ) Φ`
solves `-∇·(K∇φ) = f(μ) σ` in `Ω` with `K∇φ·ν = 0` on the boundary. -/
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

/-- Small-tumour equilibrium phases: a positive kill threshold admits a positive, increasing mass
branch and stationary immune fields. Mass uniqueness is local: among masses in `(0, μStar)` with
classical positive stationary fields. No uniqueness of the field tuple is asserted. For a
mass-conserving growth-fragmentation operator with positive normalized principal profile `N`, a
principal eigenvalue below the threshold gives an equilibrium with size profile
`μ̄₁(lambda) N / ∫ z N` and mass `μ̄₁(lambda)`. This refinement uses `EquilibriumPhase`, which is
specialized to zero protumour growth enhancement (`b₁ = 0`).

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
