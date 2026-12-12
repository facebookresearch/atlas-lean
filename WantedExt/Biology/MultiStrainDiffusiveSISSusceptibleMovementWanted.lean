/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Restricting the movement of susceptibles in the multi-strain diffusive SIS model

Lou and Salako study the multi-strain SIS model with diffusion and environmental
heterogeneity, their system (1):

  `∂_t S = d_S ΔS + Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)`,
  `∂_t I_i = d_i ΔI_i − γ_i I_i + β_i S I_i / (S + Σ_j I_j)`,  `i = 1, …, k`,

in a bounded domain `Ω ⊆ ℝⁿ` with smooth boundary and outer unit normal `ν`, with no-flux
boundary conditions `d_S ∂_ν S = d_i ∂_ν I_i = 0`, transmission and recovery rates `β_i`,
`γ_i` positive and Hölder continuous on `Ω̄`, infected diffusion rates `d_i > 0`, no
co-infection, and conserved total mass `N = ∫_Ω (S + Σ_i I_i) > 0`. The domain, the rates
and the source's positive initial data are those of
`WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted`, whose `threshold_dynamics`
states the companion threshold result of the same source for `d_S > 0`.

`𝕽_i = β_i/γ_i` is the local basic reproduction function of strain `i`, `𝕽 = max_i 𝕽_i`
the local reproduction function of the disease, `H⁻ = {x ∈ Ω̄ : 𝕽(x) < 1}` the common
safety (low-risk) region of all the strains, which is nonempty exactly when
`min_{Ω̄} 𝕽 < 1`, and `Σ_i = {x ∈ Ω̄ : 𝕽_i(x) > max_{j ≠ i} 𝕽_j(x)}` the dominant area of
strain `i`; for `k = 2` the difference `𝕽_1 − 𝕽_2` changes sign exactly when both dominant
areas are nonempty.

`restricting_susceptible_movement` collects the source's Theorem 2.3 (the total infected
density at a coexistence endemic equilibrium is of the order of `d_S`), the first assertion
of its Theorem 2.5 (a complete lock-down of the susceptibles eradicates every strain when
there is a common safety region), its Theorem 2.4 (with no common safety region two strains
can survive the restriction of susceptible movement) and, for a single strain under
lock-down, its Theorem 2.6(ii) and Theorem 2.8 (the unique endemic equilibrium and its
global attractivity).

Points where the statement makes the source precise:

* An endemic equilibrium is an equilibrium with a positive infected component, and a
  coexistence endemic equilibrium one all of whose infected components are positive; as in
  the source's display (6), where a positive solution is one with
  `0 < min{S(x), I_1(x), I_2(x)}` for `x ∈ Ω̄`, positivity is read pointwise on `Ω̄`.
* For `d_S = 0` the susceptible equation of (1) is an ordinary differential equation at
  each point of `Ω` and the source's boundary condition `d_S ∂_ν S = 0` is vacuous, so the
  lock-down solutions (`IsLockdownSolution`) and lock-down equilibria
  (`IsLockdownEquilibrium`) ask nothing of `S` in the space variable beyond continuity on
  `Ω̄`. Reading the companion module's `IsClassicalSolution` at `d_S = 0` would instead
  require `S(t, ·)` to be twice continuously differentiable on `Ω` and to satisfy a Neumann
  condition, neither of which the source assumes, so that predicate is not used here.
* Following the companion module, a quotient with vanishing denominator counts as `0`, and
  convergence is measured in the source's uniform norm on `Ω̄` (`spatialSupNorm`). For the
  equilibria of Theorem 2.4, which are continuous on `Ω̄`, uniform convergence on `Ω̄` as
  `d_S → 0` is the source's uniform convergence on `Ω`.
* `min_{Ω̄} 𝕽_1 > 1` of Theorems 2.6 and 2.8 is stated pointwise as `1 < 𝕽_1` on `Ω̄`, which
  agrees with it because `Ω̄` is compact and `𝕽_1` is continuous; likewise the hypothesis
  `min_{Ω̄} 𝕽 < 1` of Theorem 2.5 is stated as `H⁻ ≠ ∅`, the form the source uses for
  Theorem 2.3.
* "`𝕽_1 − 𝕽_2` changes sign on `Ω`" reads: each of `𝕽_1 < 𝕽_2` and `𝕽_2 < 𝕽_1` holds
  somewhere in `Ω`.

The statement leaves out the source's Theorems 2.1, 2.2 and 2.9, parts (i) and (ii) of its
Theorem 2.5, and the identification, in Theorem 2.4, of the limit as `d_S → 0` with the
unique positive solution of the source's limit system (6): only its positivity is stated.

Source: Y. Lou and R. B. Salako, *Control strategies for a multi-strain epidemic model*,
Bull. Math. Biol. 84 (2022), 10, Section 2 (system (1), notations and definitions) and
Theorems 2.3, 2.4, 2.5, 2.6 and 2.8, https://doi.org/10.1007/s11538-021-00957-6.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Fin.VecNotation
public import WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted

@[expose] public section

namespace WantedExt.Biology.MultiStrainDiffusiveSISSusceptibleMovementWanted

open MeasureTheory Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted
  (HasSmoothBoundaryAndNormal PositiveHolderRate PositiveInitialData spatialSupNorm)

/-- The local reproduction function of the disease, `𝕽(x) = max_i β_i(x)/γ_i(x)`, the
largest of the local basic reproduction functions `𝕽_i = β_i/γ_i` of the strains. -/
noncomputable def localReproduction {n k : ℕ} (β γ : Fin k → E n → ℝ) (x : E n) : ℝ :=
  sSup (Set.range fun i => β i x / γ i x)

/-- The common safety region `H⁻ = {x ∈ Ω̄ : 𝕽(x) < 1}` of all the strains: the points of
the closed domain at which every strain has a local basic reproduction function below one.
It is nonempty exactly when `min_{x ∈ Ω̄} 𝕽(x) < 1`. -/
def safetyRegion {n k : ℕ} (Ω : Set (E n)) (β γ : Fin k → E n → ℝ) : Set (E n) :=
  {x ∈ closure Ω | localReproduction β γ x < 1}

/-- An equilibrium `(S, I_1, …, I_k)` of mass `N` of the multi-strain diffusive SIS model:
a time-independent nonnegative classical solution, continuous and continuously
differentiable on the closed domain and twice continuously differentiable on `Ω`, of
`0 = d_S ΔS + Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)` and
`0 = d_i ΔI_i + β_i S I_i / (S + Σ_j I_j) − γ_i I_i` on `Ω` (a quotient with zero
denominator counts as `0`), with the no-flux boundary conditions
`d_S ∂_ν S = d_i ∂_ν I_i = 0` on `∂Ω` and `∫_Ω (S + Σ_i I_i) = N`. Spatial derivatives at
the boundary are taken within the closed domain. -/
def IsEquilibrium {n k : ℕ} (Ω : Set (E n)) (ν : E n → E n) (dS : ℝ) (d : Fin k → ℝ)
    (β γ : Fin k → E n → ℝ) (N : ℝ) (S : E n → ℝ) (I : Fin k → E n → ℝ) : Prop :=
  ContinuousOn S (closure Ω) ∧ (∀ i, ContinuousOn (I i) (closure Ω)) ∧
  ContDiffOn ℝ 1 S (closure Ω) ∧ (∀ i, ContDiffOn ℝ 1 (I i) (closure Ω)) ∧
  ContDiffOn ℝ 2 S Ω ∧ (∀ i, ContDiffOn ℝ 2 (I i) Ω) ∧
  (∀ x ∈ closure Ω, 0 ≤ S x ∧ ∀ i, 0 ≤ I i x) ∧
  (∫ x in Ω, S x + ∑ i, I i x) = N ∧
  (∀ x ∈ Ω, dS * Laplacian.laplacian S x + (∑ i, γ i x * I i x) -
    S x * (∑ i, β i x * I i x) / (S x + ∑ j, I j x) = 0) ∧
  (∀ x ∈ Ω, ∀ i, d i * Laplacian.laplacian (I i) x +
    β i x * S x * I i x / (S x + ∑ j, I j x) - γ i x * I i x = 0) ∧
  (∀ x ∈ frontier Ω, dS * fderivWithin ℝ S (closure Ω) x (ν x) = 0 ∧
    ∀ i, d i * fderivWithin ℝ (I i) (closure Ω) x (ν x) = 0)

/-- A coexistence endemic equilibrium: an equilibrium whose infected densities are all
positive on the closed domain. -/
def IsCoexistenceEquilibrium {n k : ℕ} (Ω : Set (E n)) (ν : E n → E n) (dS : ℝ)
    (d : Fin k → ℝ) (β γ : Fin k → E n → ℝ) (N : ℝ) (S : E n → ℝ)
    (I : Fin k → E n → ℝ) : Prop :=
  IsEquilibrium Ω ν dS d β γ N S I ∧ ∀ i, ∀ x ∈ closure Ω, 0 < I i x

/-- A nonnegative global classical solution `(S, I_1, …, I_k)` of mass `N` of the
multi-strain SIS model under a complete lock-down of the susceptible hosts, that is, of the
model with `d_S = 0`: `∂_t S = Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)` and
`∂_t I_i = d_i ΔI_i − γ_i I_i + β_i S I_i / (S + Σ_j I_j)` on `Ω` for `t > 0` (a quotient
with zero denominator counts as `0`), with `d_i ∂_ν I_i = 0` on `∂Ω` for `t > 0` and
`∫_Ω (S(0, x) + Σ_i I_i(0, x)) dx = N`. The susceptible equation is an ordinary
differential equation at each point, so `S` is only asked to be continuous on
`[0, ∞) × Ω̄`, nonnegative there, and differentiable in time for `t > 0`, while each
`I_i` is continuous on `[0, ∞) × Ω̄`, continuously differentiable in `(t, x)` on
`(0, ∞) × Ω̄` and twice continuously differentiable in `x` on `Ω` for `t > 0`. Spatial
derivatives at the boundary are taken within the closed domain. -/
def IsLockdownSolution {n k : ℕ} (Ω : Set (E n)) (ν : E n → E n) (d : Fin k → ℝ)
    (β γ : Fin k → E n → ℝ) (N : ℝ) (S : ℝ → E n → ℝ)
    (I : Fin k → ℝ → E n → ℝ) : Prop :=
  ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ closure Ω) ∧
  (∀ i, ContinuousOn (Function.uncurry (I i)) (Set.Ici 0 ×ˢ closure Ω)) ∧
  (∀ i, ContDiffOn ℝ 1 (Function.uncurry (I i)) (Set.Ioi 0 ×ˢ closure Ω)) ∧
  (∀ t, 0 < t → ∀ i, ContDiffOn ℝ 2 (I i t) Ω) ∧
  (∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ S t x ∧ ∀ i, 0 ≤ I i t x) ∧
  (∫ x in Ω, S 0 x + ∑ i, I i 0 x) = N ∧
  (∀ t, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun τ => S τ x)
      ((∑ i, γ i x * I i t x) -
        S t x * (∑ i, β i x * I i t x) / (S t x + ∑ j, I j t x)) t ∧
    ∀ i, HasDerivAt (fun τ => I i τ x)
      (d i * Laplacian.laplacian (I i t) x - γ i x * I i t x +
        β i x * S t x * I i t x / (S t x + ∑ j, I j t x)) t) ∧
  (∀ t, 0 < t → ∀ x ∈ frontier Ω, ∀ i,
    d i * fderivWithin ℝ (I i t) (closure Ω) x (ν x) = 0)

/-- An equilibrium of mass `N` of the multi-strain SIS model under a complete lock-down of
the susceptible hosts (`d_S = 0`): a nonnegative time-independent solution of
`0 = Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)` and
`0 = d_i ΔI_i + β_i S I_i / (S + Σ_j I_j) − γ_i I_i` on `Ω`, with `d_i ∂_ν I_i = 0` on
`∂Ω` and `∫_Ω (S + Σ_i I_i) = N`, where `S` is only asked to be continuous on `Ω̄`. -/
def IsLockdownEquilibrium {n k : ℕ} (Ω : Set (E n)) (ν : E n → E n) (d : Fin k → ℝ)
    (β γ : Fin k → E n → ℝ) (N : ℝ) (S : E n → ℝ) (I : Fin k → E n → ℝ) : Prop :=
  ContinuousOn S (closure Ω) ∧ (∀ i, ContinuousOn (I i) (closure Ω)) ∧
  (∀ i, ContDiffOn ℝ 1 (I i) (closure Ω)) ∧ (∀ i, ContDiffOn ℝ 2 (I i) Ω) ∧
  (∀ x ∈ closure Ω, 0 ≤ S x ∧ ∀ i, 0 ≤ I i x) ∧
  (∫ x in Ω, S x + ∑ i, I i x) = N ∧
  (∀ x ∈ Ω, (∑ i, γ i x * I i x) -
    S x * (∑ i, β i x * I i x) / (S x + ∑ j, I j x) = 0) ∧
  (∀ x ∈ Ω, ∀ i, d i * Laplacian.laplacian (I i) x +
    β i x * S x * I i x / (S x + ∑ j, I j x) - γ i x * I i x = 0) ∧
  (∀ x ∈ frontier Ω, ∀ i, d i * fderivWithin ℝ (I i) (closure Ω) x (ν x) = 0)

/-- The constant infected density `I_e = N / ∫_Ω 𝕽_1/(𝕽_1 − 1)` of the single-strain
lock-down endemic equilibrium, with `𝕽_1 = β/γ` (source, display (9)). -/
noncomputable def lockdownEndemicInfected {n : ℕ} (Ω : Set (E n)) (β γ : E n → ℝ)
    (N : ℝ) : ℝ :=
  N / ∫ x in Ω, β x / γ x / (β x / γ x - 1)

/-- The susceptible density `S_e(x) = I_e / (𝕽_1(x) − 1)` of the single-strain lock-down
endemic equilibrium, with `𝕽_1 = β/γ` and `I_e` its constant infected density (source,
display (9)). -/
noncomputable def lockdownEndemicSusceptible {n : ℕ} (Ω : Set (E n)) (β γ : E n → ℝ)
    (N : ℝ) (x : E n) : ℝ :=
  lockdownEndemicInfected Ω β γ N / (β x / γ x - 1)

/-- **Restricting the movement of susceptibles in the multi-strain diffusive SIS model**
(Lou–Salako 2022, Theorems 2.3, 2.4, 2.5, 2.6(ii) and 2.8). On a bounded connected nonempty
smooth domain `Ω` in positive dimension with outer unit normal `ν`, with at least one
strain, positive infected diffusion rates and positive Hölder continuous transmission and
recovery rates `β_i`, `γ_i` on `Ω̄`, and total population `N > 0`:

1. (Small susceptible movement, Theorem 2.3.) If the common safety region
   `H⁻ = {x ∈ Ω̄ : 𝕽(x) < 1}` is nonempty, there is `M > 0`, independent of the susceptible
   diffusion rate `d_S`, such that every coexistence endemic equilibrium satisfies
   `1/M ≤ (Σ_i I_i(x))/d_S ≤ M` for all `0 < d_S < 1` and `x ∈ Ω`.
2. (Lock-down of the susceptibles, Theorem 2.5.) If `H⁻` is nonempty, that is
   `min_{Ω̄} 𝕽 < 1`, then for `d_S = 0` every classical solution with positive initial data
   has a nonnegative limit profile `S_∞` continuous on `Ω̄` with
   `‖S(t, ·) − S_∞‖_∞ + Σ_i ‖I_i(t, ·)‖_∞ → 0`: all the strains are eradicated.
3. (No common safety region, Theorem 2.4.) For two strains with positive Hölder continuous
   rates of class `C²` on `Ω̄`, if `𝕽 > 1` on `Ω̄`, `𝕽_1 − 𝕽_2` changes sign on `Ω` and
   `β_1/β_2` is constant on `Ω̄`, then for given `D_1, D_2 > 0` there is `ε₀ > 0` such that
   for every `0 < ε < ε₀`, with infected diffusion rates `d_i = ε D_i`, there is
   `d_{S,0} > 0` such that a coexistence endemic equilibrium exists for every
   `0 < d_S < d_{S,0}`, and these equilibria converge uniformly on `Ω̄`, as `d_S → 0` from
   above, to a limit that is positive on `Ω̄`: restricting susceptible movement need not
   reduce infection.
4. (One strain under lock-down, Theorems 2.6(ii) and 2.8.) For a single strain with
   positive Hölder continuous rates `β_1`, `γ_1`, infected diffusion rate `d_1 > 0` and
   `𝕽_1 > 1` on `Ω̄`, the constant `I_e = N / ∫_Ω 𝕽_1/(𝕽_1 − 1)` is positive, the pair
   `(S_e, I_e)` with `S_e = I_e/(𝕽_1 − 1)` is a lock-down equilibrium, it is the only
   lock-down equilibrium with a positive infected density, and every lock-down solution
   with positive initial data satisfies `‖S(t, ·) − S_e‖_∞ + ‖I(t, ·) − I_e‖_∞ → 0`.

Positivity of an infected density is pointwise on `Ω̄`, as in the source's display (6);
convergence is in the uniform norm on `Ω̄`.

Source: Y. Lou and R. B. Salako, *Control strategies for a multi-strain epidemic model*,
Bull. Math. Biol. 84 (2022), 10, Theorems 2.3, 2.4, 2.5, 2.6 and 2.8,
https://doi.org/10.1007/s11538-021-00957-6. -/
theorem_wanted restricting_susceptible_movement {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (Ω : Set (E n)) (ν : E n → E n)
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hΩconnected : IsConnected Ω) (hΩnonempty : Ω.Nonempty)
    (hΩsmooth : HasSmoothBoundaryAndNormal Ω ν)
    (d : Fin k → ℝ) (β γ : Fin k → E n → ℝ)
    (hd : ∀ i, 0 < d i) (hβ : ∀ i, PositiveHolderRate Ω (β i))
    (hγ : ∀ i, PositiveHolderRate Ω (γ i)) (N : ℝ) (hN : 0 < N) :
  ((safetyRegion Ω β γ).Nonempty →
    ∃ M : ℝ, 0 < M ∧ ∀ dS : ℝ, 0 < dS → dS < 1 →
      ∀ S : E n → ℝ, ∀ I : Fin k → E n → ℝ,
        IsCoexistenceEquilibrium Ω ν dS d β γ N S I →
        ∀ x ∈ Ω, 1 / M ≤ (∑ i, I i x) / dS ∧ (∑ i, I i x) / dS ≤ M) ∧
  ((safetyRegion Ω β γ).Nonempty →
    ∀ S : ℝ → E n → ℝ, ∀ I : Fin k → ℝ → E n → ℝ,
      IsLockdownSolution Ω ν d β γ N S I → PositiveInitialData Ω S I →
      ∃ Sinf : E n → ℝ, ContinuousOn Sinf (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ Sinf x) ∧
        Tendsto (fun t => spatialSupNorm Ω (fun x => S t x - Sinf x) +
          ∑ i, spatialSupNorm Ω (I i t)) atTop (𝓝 0)) ∧
  (∀ β₁ β₂ γ₁ γ₂ : E n → ℝ, ∀ D₁ D₂ : ℝ,
    PositiveHolderRate Ω β₁ → PositiveHolderRate Ω β₂ →
    PositiveHolderRate Ω γ₁ → PositiveHolderRate Ω γ₂ →
    ContDiffOn ℝ 2 β₁ (closure Ω) → ContDiffOn ℝ 2 β₂ (closure Ω) →
    ContDiffOn ℝ 2 γ₁ (closure Ω) → ContDiffOn ℝ 2 γ₂ (closure Ω) →
    0 < D₁ → 0 < D₂ →
    (∀ x ∈ closure Ω, 1 < localReproduction ![β₁, β₂] ![γ₁, γ₂] x) →
    (∃ x ∈ Ω, β₁ x / γ₁ x < β₂ x / γ₂ x) → (∃ x ∈ Ω, β₂ x / γ₂ x < β₁ x / γ₁ x) →
    (∃ c : ℝ, ∀ x ∈ closure Ω, β₁ x / β₂ x = c) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ dS₀ : ℝ, 0 < dS₀ ∧
        ∃ S : ℝ → E n → ℝ, ∃ I : Fin 2 → ℝ → E n → ℝ,
          ∃ Slim : E n → ℝ, ∃ Ilim : Fin 2 → E n → ℝ,
            (∀ dS : ℝ, 0 < dS → dS < dS₀ →
              IsCoexistenceEquilibrium Ω ν dS ![ε * D₁, ε * D₂] ![β₁, β₂] ![γ₁, γ₂] N
                (S dS) fun i => I i dS) ∧
            (∀ x ∈ closure Ω, 0 < Slim x ∧ ∀ i, 0 < Ilim i x) ∧
            Tendsto (fun dS => spatialSupNorm Ω (fun x => S dS x - Slim x) +
              ∑ i, spatialSupNorm Ω fun x => I i dS x - Ilim i x) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  ∀ β₁ γ₁ : E n → ℝ, ∀ d₁ : ℝ,
    PositiveHolderRate Ω β₁ → PositiveHolderRate Ω γ₁ → 0 < d₁ →
    (∀ x ∈ closure Ω, 1 < β₁ x / γ₁ x) →
    0 < lockdownEndemicInfected Ω β₁ γ₁ N ∧
    IsLockdownEquilibrium Ω ν ![d₁] ![β₁] ![γ₁] N
      (lockdownEndemicSusceptible Ω β₁ γ₁ N)
      ![fun _ => lockdownEndemicInfected Ω β₁ γ₁ N] ∧
    (∀ S : E n → ℝ, ∀ I : Fin 1 → E n → ℝ,
      IsLockdownEquilibrium Ω ν ![d₁] ![β₁] ![γ₁] N S I →
      (∀ x ∈ closure Ω, 0 < I 0 x) →
      Set.EqOn S (lockdownEndemicSusceptible Ω β₁ γ₁ N) (closure Ω) ∧
      Set.EqOn (I 0) (fun _ => lockdownEndemicInfected Ω β₁ γ₁ N) (closure Ω)) ∧
    ∀ S : ℝ → E n → ℝ, ∀ I : Fin 1 → ℝ → E n → ℝ,
      IsLockdownSolution Ω ν ![d₁] ![β₁] ![γ₁] N S I → PositiveInitialData Ω S I →
      Tendsto (fun t => spatialSupNorm Ω
          (fun x => S t x - lockdownEndemicSusceptible Ω β₁ γ₁ N x) +
        spatialSupNorm Ω fun x => I 0 t x - lockdownEndemicInfected Ω β₁ γ₁ N)
        atTop (𝓝 0)

end WantedExt.Biology.MultiStrainDiffusiveSISSusceptibleMovementWanted
