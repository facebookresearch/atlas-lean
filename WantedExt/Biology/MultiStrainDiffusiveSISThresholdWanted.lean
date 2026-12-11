/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On IsWeakPartialDerivOn)

/-- A smooth boundary with its outer unit normal, expressed using local defining functions
that are negative inside the domain. -/
def HasSmoothBoundaryAndNormal {n : ℕ} (Ω : Set (E n)) (ν : E n → E n) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set (E n), ∃ ρ : E n → ℝ,
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    Ω ∩ U = {y | y ∈ U ∧ ρ y < 0} ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- A strictly positive Hölder continuous rate on the closed domain. -/
def PositiveHolderRate {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 < f x) ∧
    ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ≥0, HolderOnWith C α f (closure Ω)

/-- The single-strain Rayleigh quotients `(∫_Ω β φ²) / (∫_Ω (d |∇φ|² + γ φ²))` over `φ ∈ H¹(Ω)` that
are not almost everywhere zero on `Ω`, where `|∇φ|² = Σ_j (∂_j φ)²` for square-integrable weak
partial derivatives `∂_j φ` of `φ` on `Ω`. -/
noncomputable def rayleighValues {n : ℕ} (Ω : Set (E n)) (d : ℝ)
    (β γ : E n → ℝ) : Set ℝ :=
  {r | ∃ φ : E n → ℝ, ∃ Dφ : Fin n → E n → ℝ,
    MemH1On Ω φ ∧ ¬ (φ =ᵐ[volume.restrict Ω] 0) ∧
    (∀ j, MemLp (Dφ j) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j φ (Dφ j)) ∧
    r = (∫ x in Ω, β x * φ x ^ 2) /
      (∫ x in Ω, d * (∑ j, Dφ j x ^ 2) + γ x * φ x ^ 2)}

/-- The basic reproduction number of one strain: the supremum of its Rayleigh values,
`sup {(∫_Ω β φ²) / (∫_Ω (d |∇φ|² + γ φ²)) : φ ∈ H¹(Ω), φ ≠ 0}`, taken as `0` when that set is empty
or not bounded above. It depends only on the strain's infected diffusion rate `d`, its transmission
and recovery rates `β` and `γ`, and the domain. -/
noncomputable def reproductionNumber {n : ℕ} (Ω : Set (E n)) (d : ℝ)
    (β γ : E n → ℝ) : ℝ :=
  sSup (rayleighValues Ω d β γ)

/-- The largest single-strain reproduction number. In particular susceptible diffusion is
absent from its parameters. For at least one strain this supremum is a finite maximum. -/
noncomputable def overallReproductionNumber {n k : ℕ} (Ω : Set (E n))
    (d : Fin k → ℝ) (β γ : Fin k → E n → ℝ) : ℝ :=
  sSup (Set.range (fun i => reproductionNumber Ω (d i) (β i) (γ i)))

/-- The uniform norm on the closed spatial domain. -/
noncomputable def spatialSupNorm {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' closure Ω)

/-- Initial susceptible and infected densities that are nonnegative and not identically zero
on the closed domain, separately for the susceptible population and each strain. This is the
meaning of positive initial data in Lou–Salako, Section 2. -/
def PositiveInitialData {n k : ℕ} (Ω : Set (E n))
    (S : ℝ → E n → ℝ) (I : Fin k → ℝ → E n → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 ≤ S 0 x) ∧ (∃ x ∈ closure Ω, S 0 x ≠ 0) ∧
    ∀ i, (∀ x ∈ closure Ω, 0 ≤ I i 0 x) ∧ (∃ x ∈ closure Ω, I i 0 x ≠ 0)

/-- A nonnegative global classical solution `(S, I_1, …, I_k)` of the multi-strain SIS equations
`∂_t S = d_S ΔS + Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)` and
`∂_t I_i = d_i ΔI_i − γ_i I_i + β_i S I_i / (S + Σ_j I_j)` in `Ω` for `t > 0` (a quotient with zero
denominator counts as `0`): continuous on `[0, ∞) × Ω̄`, continuously differentiable in `(t, x)` on
`(0, ∞) × Ω̄`, twice continuously differentiable in `x` on `Ω` for `t > 0`, nonnegative on
`[0, ∞) × Ω̄`, with homogeneous Neumann boundary conditions `∂_ν S = ∂_ν I_i = 0` on `∂Ω` for
`t > 0` and initial total mass `∫_Ω (S(0, x) + Σ_i I_i(0, x)) dx = N`. Spatial derivatives at the
boundary are taken within the closed domain. -/
def IsClassicalSolution {n k : ℕ} (Ω : Set (E n)) (ν : E n → E n)
    (dS : ℝ) (d : Fin k → ℝ) (β γ : Fin k → E n → ℝ) (N : ℝ)
    (S : ℝ → E n → ℝ) (I : Fin k → ℝ → E n → ℝ) : Prop :=
  ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ closure Ω) ∧
  (∀ i, ContinuousOn (Function.uncurry (I i)) (Set.Ici 0 ×ˢ closure Ω)) ∧
  ContDiffOn ℝ 1 (Function.uncurry S) (Set.Ioi 0 ×ˢ closure Ω) ∧
  (∀ i, ContDiffOn ℝ 1 (Function.uncurry (I i)) (Set.Ioi 0 ×ˢ closure Ω)) ∧
  (∀ t, 0 < t → ContDiffOn ℝ 2 (S t) Ω ∧ ∀ i, ContDiffOn ℝ 2 (I i t) Ω) ∧
  (∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ S t x ∧ ∀ i, 0 ≤ I i t x) ∧
  (∫ x in Ω, S 0 x + ∑ i, I i 0 x) = N ∧
  (∀ t, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun τ => S τ x)
      (dS * Laplacian.laplacian (S t) x + (∑ i, γ i x * I i t x) -
        S t x * (∑ i, β i x * I i t x) / (S t x + ∑ j, I j t x)) t ∧
    ∀ i, HasDerivAt (fun τ => I i τ x)
      (d i * Laplacian.laplacian (I i t) x - γ i x * I i t x +
        β i x * S t x * I i t x / (S t x + ∑ j, I j t x)) t) ∧
  (∀ t, 0 < t → ∀ x ∈ frontier Ω,
    fderivWithin ℝ (S t) (closure Ω) x (ν x) = 0 ∧
      ∀ i, fderivWithin ℝ (I i t) (closure Ω) x (ν x) = 0)

/-- A disease-free equilibrium of mass `N`: infected densities are zero, while the
susceptible density is a nonnegative stationary Neumann solution. -/
def IsDiseaseFreeEquilibrium {n : ℕ} (Ω : Set (E n)) (ν : E n → E n)
    (dS N : ℝ) (s : E n → ℝ) : Prop :=
  ContinuousOn s (closure Ω) ∧ ContDiffOn ℝ 1 s (closure Ω) ∧ ContDiffOn ℝ 2 s Ω ∧
  (∀ x ∈ closure Ω, 0 ≤ s x) ∧ (∫ x in Ω, s x) = N ∧
  (∀ x ∈ Ω, dS * Laplacian.laplacian s x = 0) ∧
  ∀ x ∈ frontier Ω, fderivWithin ℝ s (closure Ω) x (ν x) = 0

/-- **Threshold dynamics of the multi-strain diffusive SIS model.** On a bounded connected
nonempty smooth domain in positive dimension, with at least two strains, positive infected
diffusion and positive Hölder transmission and recovery rates, fix total population `N > 0`.
For every susceptible diffusion rate `dS > 0`, classical solutions whose initial susceptible
profile and each initial infected profile are nonnegative and not identically zero on the closed
domain (the source's positive initial data) conserve mass. Every strain whose reproduction number
is at most one becomes uniformly extinct;
if the maximum is at most one, the sum of the susceptible uniform error and all infected uniform
norms tends to zero, towards the unique disease-free equilibrium `S = N / |Ω|`, `I = 0`.
If the maximum exceeds one, a positive lower bound for the limiting inferior of the spatial
minimum of total infection exists uniformly over initial data of this fixed mass.

The Rayleigh sets are nonempty and bounded above. Each reproduction number is at least the
ratio of integrated transmission and recovery, with equality exactly when their pointwise ratio
is constant on the closed domain. The reproduction numbers have no susceptible-diffusion
parameter, and all threshold implications below hold for every positive `dS`.
Here "domain" explicitly includes openness, connectedness and nonemptiness; smooth boundary and
outer normal are encoded by local regular defining functions. Equilibria are unique on the
closed domain, irrespective of the ambient functions' values outside it.

Source: Y. Lou and R. B. Salako, *Control strategies for a multi-strain epidemic model*,
Bull. Math. Biol. 84 (2022), 10, Theorem 2.1 and Section 2,
https://doi.org/10.1007/s11538-021-00957-6. -/
theorem_wanted threshold_dynamics {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (Ω : Set (E n)) (ν : E n → E n)
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hΩconnected : IsConnected Ω) (hΩnonempty : Ω.Nonempty)
    (hΩsmooth : HasSmoothBoundaryAndNormal Ω ν)
    (d : Fin k → ℝ) (β γ : Fin k → E n → ℝ)
    (hd : ∀ i, 0 < d i) (hβ : ∀ i, PositiveHolderRate Ω (β i))
    (hγ : ∀ i, PositiveHolderRate Ω (γ i)) (N : ℝ) (hN : 0 < N) :
  (∀ i, (rayleighValues Ω (d i) (β i) (γ i)).Nonempty ∧
    BddAbove (rayleighValues Ω (d i) (β i) (γ i)) ∧
    (∫ x in Ω, β i x) / (∫ x in Ω, γ i x) ≤ reproductionNumber Ω (d i) (β i) (γ i) ∧
    (reproductionNumber Ω (d i) (β i) (γ i) =
        (∫ x in Ω, β i x) / (∫ x in Ω, γ i x) ↔
      ∃ c : ℝ, ∀ x ∈ closure Ω, β i x / γ i x = c)) ∧
  ∀ dS : ℝ, 0 < dS →
    IsDiseaseFreeEquilibrium Ω ν dS N (fun _ => N / (volume Ω).toReal) ∧
    (∀ s : E n → ℝ, IsDiseaseFreeEquilibrium Ω ν dS N s →
      Set.EqOn s (fun _ => N / (volume Ω).toReal) (closure Ω)) ∧
    (∀ S : ℝ → E n → ℝ, ∀ I : Fin k → ℝ → E n → ℝ,
      IsClassicalSolution Ω ν dS d β γ N S I → PositiveInitialData Ω S I →
      (∀ t, 0 ≤ t → (∫ x in Ω, S t x + ∑ i, I i t x) = N) ∧
      (∀ i, reproductionNumber Ω (d i) (β i) (γ i) ≤ 1 →
        Tendsto (fun t => spatialSupNorm Ω (I i t)) atTop (𝓝 0)) ∧
      (overallReproductionNumber Ω d β γ ≤ 1 →
        Tendsto (fun t => spatialSupNorm Ω (fun x => S t x - N / (volume Ω).toReal) +
          ∑ i, spatialSupNorm Ω (I i t)) atTop (𝓝 0))) ∧
    (1 < overallReproductionNumber Ω d β γ →
      ∃ m : ℝ, 0 < m ∧
        ∀ S : ℝ → E n → ℝ, ∀ I : Fin k → ℝ → E n → ℝ,
          IsClassicalSolution Ω ν dS d β γ N S I → PositiveInitialData Ω S I →
          m ≤ Filter.liminf (fun t => sInf ((fun x => ∑ i, I i t x) '' closure Ω)) atTop)

end WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted
