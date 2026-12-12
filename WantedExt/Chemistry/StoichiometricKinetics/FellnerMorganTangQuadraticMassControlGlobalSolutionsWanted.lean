/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic systems

Let `Ω ⊆ ℝ^d` (`d ≥ 1`) be a bounded domain with smooth boundary, `d_i > 0`, and let
`f : ℝ^m → ℝ^m` be locally Lipschitz, quasi-positive, mass controlled and of at most quadratic
growth. Then `∂_t u_i = d_i Δ u_i + f_i(u)` with homogeneous Neumann conditions and nonnegative
`L^∞` initial data has a unique global classical solution, nonnegative and bounded on every
finite time window. For the mass-action system of `A₁ + A₂ ⇌ A₃ + A₄` the solution is bounded
uniformly in time, the four pair masses are conserved, and a vanishing pair mass forces two
species to vanish while the other two solve heat equations.

Conventions: `Ω ⊆ EuclideanSpace ℝ (Fin d)` is open, bounded and connected, with boundary given
locally by smooth defining functions with nonvanishing gradient, and `ν` is the outer unit
normal. Species are indexed by `Fin m` (for the four-species example, `A₁, …, A₄` are
`0, 1, 2, 3`). Norms on `ℝ^m` are sup norms, which changes the growth constant only. A global
classical solution is `C²` in space up to the boundary and differentiable in time on
`(0, ∞) × closure Ω` with continuous time derivative and continuous values, solves the equation
in `Ω` and the Neumann condition on `∂Ω` for `t > 0`, and attains the initial data in
`L¹(Ω)` as `t → 0⁺`. Sup norms over `closure Ω` of the continuous solution are its
`L^∞(Ω)` norms. Initial data are a.e. nonnegative and essentially bounded.

Sources: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic
systems with mass control in arbitrary dimensions*, Annales de l'Institut Henri Poincaré C,
Analyse non linéaire 37 (2020), no. 2, 281–307, https://doi.org/10.1016/j.anihpc.2019.09.003;
M. Pierre, *Global existence in reaction-diffusion systems with control of mass: a survey*,
Milan Journal of Mathematics 78 (2010), no. 2, 417–455,
https://doi.org/10.1007/s00032-010-0133-4.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory Filter
open scoped Topology

/-- The Laplacian `Δg(x) = ∑_k ⟨e_k, D(∇g)(x) e_k⟩` of a scalar function on `ℝ^d`.

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
noncomputable def fmtLaplacian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
    (fderiv ℝ (gradient g) x (EuclideanSpace.single k 1))

/-- `Ω` is a bounded domain with smooth boundary and outer unit normal `ν`: open, bounded and
connected, and near every boundary point `x₀` there are a neighborhood `U` and a smooth `φ`
with `Ω ∩ U = {φ < 0} ∩ U`, `∇φ ≠ 0` on `U ∩ ∂Ω`, and `ν = ∇φ / ‖∇φ‖` there.

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
def IsFMTSmoothDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
      ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x

/-- The hypotheses on the nonlinearity `f`: locally Lipschitz; quasi-positive
(`f_i(u) ≥ 0` whenever `u ≥ 0` and `u_i = 0`); mass control (some `a_i > 0`, `K₀, K₁ ≥ 0` with
`∑_i a_i f_i(u) ≤ K₀ + K₁ ∑_i u_i` on `[0, ∞)^m`); quadratic growth (`‖f(u)‖ ≤ K (1 + ‖u‖²)`
on `[0, ∞)^m`).

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
def FMTNonlinearity {m : ℕ} (f : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  LocallyLipschitz f ∧
  (∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∀ i, u i = 0 → 0 ≤ f u i) ∧
  (∃ (a : Fin m → ℝ) (K₀ K₁ : ℝ), (∀ i, 0 < a i) ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧
    ∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∑ i, a i * f u i ≤ K₀ + K₁ * ∑ i, u i) ∧
  ∃ K : ℝ, ∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ‖f u‖ ≤ K * (1 + ‖u‖ ^ 2)

/-- Nonnegative `L^∞` initial data on `Ω`: each component is a.e. strongly measurable on `Ω`,
a.e. nonnegative and essentially bounded.

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
def FMTInitialData {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  (∀ i, AEStronglyMeasurable (fun x ↦ u₀ x i) (volume.restrict Ω)) ∧
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), ∀ i, 0 ≤ u₀ x i ∧ u₀ x i ≤ C

/-- `u(t, x)` is a global classical solution of `∂_t u_i = D_i Δ u_i + f_i(u)` in `Ω`,
`ν · ∇u_i = 0` on `∂Ω`, `u(0) = u₀`: for every `t > 0`, `u(t)` is `C²` on an open
neighborhood of `closure Ω`; `u` is continuous and has a continuous time derivative on
`(0, ∞) × closure Ω`; the equation holds in `Ω` and the Neumann condition on `∂Ω`; and
`u(t) → u₀` in `L¹(Ω)` as `t → 0⁺`.

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
def FMTIsGlobalClassicalSolution {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D : Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 (u t) U) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2)
    (Set.Ioi 0 ×ˢ closure Ω) ∧
  (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ u τ p.2) p.1)
    (Set.Ioi 0 ×ˢ closure Ω) ∧
  (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ i,
    deriv (fun τ ↦ u τ x i) t = D i * fmtLaplacian (fun z ↦ u t z i) x + f (u t x) i) ∧
  (∀ t : ℝ, 0 < t → ∀ x ∈ frontier Ω, ∀ i, inner ℝ (ν x) (gradient (fun z ↦ u t z i) x) = 0) ∧
  Tendsto (fun t ↦ ∫ x in Ω, ∑ i, |u t x i - u₀ x i|) (𝓝[>] 0) (𝓝 0)

/-- `u` is bounded on `(0, T) × closure Ω` for every finite `T`.

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
def FMTBoundedOnFiniteTimes {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ closure Ω, ∀ i, |u t x i| ≤ C

/-- The mass-action nonlinearity of `A₁ + A₂ ⇌ A₃ + A₄` with rate constants `k₊, k₋`:
`f(u) = (k₋ u₃ u₄ - k₊ u₁ u₂) (1, 1, -1, -1)` (species `0, 1, 2, 3`).

Sources: K. Fellner, J. Morgan and B. Q. Tang, Ann. Inst. H. Poincaré C 37 (2020), 281–307,
https://doi.org/10.1016/j.anihpc.2019.09.003. -/
noncomputable def fmtFourSpeciesNonlinearity (kp km : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (km * u 2 * u 3 - kp * u 0 * u 1) • ![1, 1, -1, -1]

/-- Fellner–Morgan–Tang, part (1): in every dimension `d ≥ 1`, under quasi-positivity, mass
control and quadratic growth, the system with Neumann conditions and nonnegative `L^∞`
initial data has a global classical solution that is nonnegative and bounded on every finite
time window, and it is unique among global classical solutions bounded on finite windows.

Sources: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic
systems with mass control in arbitrary dimensions*, Ann. Inst. H. Poincaré C Anal. Non Linéaire
37 (2020), 281–307, https://doi.org/10.1016/j.anihpc.2019.09.003. -/
public theorem_wanted fmt_global_classical_solution {d m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D : Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    1 ≤ d → IsFMTSmoothDomain Ω ν → (∀ i, 0 < D i) → FMTNonlinearity f →
      FMTInitialData Ω u₀ →
        ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
          FMTIsGlobalClassicalSolution Ω ν D f u₀ u ∧ FMTBoundedOnFiniteTimes Ω u ∧
          (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, ∀ i, 0 ≤ u t x i) ∧
          ∀ v : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
            FMTIsGlobalClassicalSolution Ω ν D f u₀ v → FMTBoundedOnFiniteTimes Ω v →
              ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, v t x = u t x

/-- Fellner–Morgan–Tang, part (2): for `A₁ + A₂ ⇌ A₃ + A₄` with `k₊, k₋ > 0`, every global
classical solution bounded on finite windows with nonnegative `L^∞` data is bounded uniformly
in time; the masses `∫_Ω (u_i + u_j)` for the pairs `(A₁, A₃)`, `(A₁, A₄)`, `(A₂, A₃)`,
`(A₂, A₄)` are conserved; and if one of these pair masses vanishes initially, those two
species vanish identically on `(0, ∞) × closure Ω` while the remaining two solve the
decoupled heat equations `∂_t u_k = D_k Δ u_k` in `Ω`. A tuple `(i, j, k, l)` below lists a
pair `(i, j)` and its complementary pair `(k, l)`.

Sources: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic
systems with mass control in arbitrary dimensions*, Ann. Inst. H. Poincaré C Anal. Non Linéaire
37 (2020), 281–307, https://doi.org/10.1016/j.anihpc.2019.09.003. -/
public theorem_wanted fmt_four_species_uniform_bounds {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D : Fin 4 → ℝ) (kp km : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ) :
    1 ≤ d → IsFMTSmoothDomain Ω ν → (∀ i, 0 < D i) → 0 < kp → 0 < km →
      FMTInitialData Ω u₀ →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ,
          FMTIsGlobalClassicalSolution Ω ν D (fmtFourSpeciesNonlinearity kp km) u₀ u →
            FMTBoundedOnFiniteTimes Ω u →
              (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, ∀ i, |u t x i| ≤ C) ∧
              ∀ q ∈ ({(0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2)} :
                  Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)),
                (∀ t : ℝ, 0 < t → ∫ x in Ω, (u t x q.1 + u t x q.2.1) =
                  ∫ x in Ω, (u₀ x q.1 + u₀ x q.2.1)) ∧
                ((∫ x in Ω, (u₀ x q.1 + u₀ x q.2.1)) = 0 →
                  (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, u t x q.1 = 0 ∧ u t x q.2.1 = 0) ∧
                  ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ k ∈ ({q.2.2.1, q.2.2.2} : Finset (Fin 4)),
                    deriv (fun τ ↦ u τ x k) t = D k * fmtLaplacian (fun z ↦ u t z k) x)

end WantedExt.Chemistry.StoichiometricKinetics
