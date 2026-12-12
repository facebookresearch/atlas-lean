/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Lieb's convex-analytic Legendre–Fenchel duality theorem for density-functional theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter MeasureTheory Topology

/-- `v ∈ L^{3/2}(ℝ³) + L^∞(ℝ³)`, the dual space `X*` of external potentials. -/
def IsDualPotential (v : Position → ℝ) : Prop :=
  ∃ v₁ v₂ : Position → ℝ, MemLp v₁ (3 / 2) ∧ MemLp v₂ ⊤ ∧ v = v₁ + v₂

/-- The norm of `L^{3/2} + L^∞`: `‖v‖ = inf {‖v₁‖_{3/2} + ‖v₂‖_∞ : v = v₁ + v₂}`. -/
def dualPotentialNorm (v : Position → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ v₁ v₂ : Position → ℝ, MemLp v₁ (3 / 2) ∧ MemLp v₂ ⊤ ∧ v = v₁ + v₂ ∧
    a = (eLpNorm v₁ (3 / 2) volume).toReal + (eLpNorm v₂ ⊤ volume).toReal}

/-- `ρ ∈ X = L¹(ℝ³) ∩ L³(ℝ³)`. -/
def IsDensitySpaceElement (ρ : Position → ℝ) : Prop :=
  MemLp ρ 1 ∧ MemLp ρ 3

/-- `E(v) = inf spec (H₀ + ∑ᵢ v(xᵢ))` for `N = n + 1` electrons with `q` spin states, where
`H₀ = ∑ᵢ -½ Δᵢ + ∑_{i<j} |xᵢ - xⱼ|⁻¹` (form sense, no nuclear repulsion constant). -/
def dftEnergy (q n : ℕ) (v : Position → ℝ) : ℝ :=
  manyBodyGroundStateEnergy q (n + 1) v 0

/-- Lieb's universal functional `F_L(ρ) = sup_{v ∈ X*} (E(v) - ∫ v ρ)`, valued in `(-∞, ∞]`. -/
def liebFunctional (q n : ℕ) (ρ : Position → ℝ) : EReal :=
  ⨆ v : {v : Position → ℝ // IsDualPotential v},
    ((dftEnergy q n v.val - ∫ x, v.val x * ρ x : ℝ) : EReal)

/-- `ρ ∈ 𝓘_N`, `N = n + 1`: `ρ ≥ 0`, `√ρ ∈ H¹(ℝ³)` and `∫ ρ = N`. -/
def IsNRepresentableDensity (n : ℕ) (ρ : Position → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧
    (∃ g, HasWeakL2Derivatives coordinateDirection (fun x => (Real.sqrt (ρ x) : ℂ)) g) ∧
    ∫ x, ρ x = (n + 1 : ℕ)

/-- The one-body density `ρ_Ψ(y) = N ∑ₛ ∫ |Ψ(s; y, x₂, …, x_N)|² dx₂ ⋯ dx_N` of an
`N`-electron state, `N = n + 1`. -/
def stateDensity {q n : ℕ} (Ψ : (Fin (n + 1) → Fin q) → (Fin (n + 1) → Position) → ℂ)
    (y : Position) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∑ s, ∫ r : Fin n → Position,
    ‖Ψ s (Fin.cons y r : Fin (n + 1) → Position)‖ ^ 2

/-- An `N`-electron density matrix `Γ = ∑ⱼ pⱼ |Ψⱼ⟩⟨Ψⱼ|` (`N = n + 1`): a countable convex
combination of admissible states with finite energy `Tr(H₀ Γ) = ∑ⱼ pⱼ ⟨Ψⱼ, H₀ Ψⱼ⟩`. Every
density matrix of finite kinetic energy has such a representation. -/
def IsMixedState (q n : ℕ) (p : ℕ → ℝ)
    (Ψ : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) → Position) → ℂ)
    (G : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → Position) → ℂ) :
    Prop :=
  (∀ j, 0 ≤ p j) ∧ HasSum p 1 ∧ (∀ j, IsAdmissibleState q (n + 1) (Ψ j) (G j)) ∧
    Summable (fun j => p j * manyBodyEnergy 0 0 (Ψ j) (G j))

/-- The pure-state Levy–Lieb functional `F_LL(ρ) = inf {⟨Ψ, H₀ Ψ⟩ : ρ_Ψ = ρ}` (`∞` if no state
has density `ρ`). -/
def levyLiebFunctional (q n : ℕ) (ρ : Position → ℝ) : EReal :=
  ⨅ (Ψ : (Fin (n + 1) → Fin q) → (Fin (n + 1) → Position) → ℂ)
    (G : (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → Position) → ℂ)
    (_ : IsAdmissibleState q (n + 1) Ψ G ∧ stateDensity Ψ =ᵐ[volume] ρ),
    ((manyBodyEnergy 0 0 Ψ G : ℝ) : EReal)

/-- Convexity of an extended-real functional on `X = L¹ ∩ L³`:
`F(tρ + (1-t)σ) ≤ t F(ρ) + (1-t) F(σ)` for `ρ, σ ∈ X` and `0 < t < 1`. -/
def IsConvexOnDensitySpace (F : (Position → ℝ) → EReal) : Prop :=
  ∀ ρ σ, IsDensitySpaceElement ρ → IsDensitySpaceElement σ → ∀ t : ℝ, 0 < t → t < 1 →
    F (t • ρ + (1 - t) • σ) ≤ (t : EReal) * F ρ + ((1 - t : ℝ) : EReal) * F σ

/-- Weak sequential lower semicontinuity on `X` for the pairing with `X* = L^{3/2} + L^∞`: if
`∫ v ρₖ → ∫ v ρ` for every `v ∈ X*`, then `F(ρ) ≤ liminf F(ρₖ)`. -/
def IsWeakSeqLowerSemicontinuous (F : (Position → ℝ) → EReal) : Prop :=
  ∀ (ρ : Position → ℝ) (ρs : ℕ → Position → ℝ), IsDensitySpaceElement ρ →
    (∀ k, IsDensitySpaceElement (ρs k)) →
    (∀ v, IsDualPotential v →
      Tendsto (fun k => ∫ x, v x * ρs k x) atTop (𝓝 (∫ x, v x * ρ x))) →
    F ρ ≤ liminf (fun k => F (ρs k)) atTop

/-- Lieb's duality theorem, part 1. Hartree atomic units, `q ≥ 1` spin states,
`N = n + 1 ≥ 1` electrons. `E(v) = inf spec (H₀ + ∑ᵢ v(xᵢ))` is concave on
`X* = L^{3/2} + L^∞` and continuous for the norm of `X*` and finite:
the energies of admissible states are bounded below for every `v ∈ X*`.

Sources: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of
Quantum Chemistry 24 (1983), no. 3, 243–277, https://doi.org/10.1002/qua.560240302. -/
public theorem_wanted dftEnergy_concave_continuous (q n : ℕ) (hq : 1 ≤ q) :
    ConcaveOn ℝ {v | IsDualPotential v} (dftEnergy q n) ∧
    (∀ v, IsDualPotential v → BddBelow {E : ℝ | ∃ Ψ G, IsAdmissibleState q (n + 1) Ψ G ∧
      E = manyBodyEnergy v 0 Ψ G}) ∧
    ∀ v, IsDualPotential v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w, IsDualPotential w →
      dualPotentialNorm (w - v) < δ → |dftEnergy q n w - dftEnergy q n v| < ε

/-- Lieb's duality theorem, part 2. `F_L` is convex and weakly (sequentially) lower
semicontinuous on `X = L¹ ∩ L³`, finite exactly on `𝓘_N`, and for every `v ∈ X*`,
`E(v) = inf_{ρ ∈ 𝓘_N} (F_L(ρ) + ∫ v ρ)`.

Sources: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of
Quantum Chemistry 24 (1983), no. 3, 243–277, https://doi.org/10.1002/qua.560240302. -/
public theorem_wanted liebFunctional_duality (q n : ℕ) (hq : 1 ≤ q) :
    IsConvexOnDensitySpace (liebFunctional q n) ∧
    IsWeakSeqLowerSemicontinuous (liebFunctional q n) ∧
    (∀ ρ, IsDensitySpaceElement ρ →
      ((∃ a : ℝ, liebFunctional q n ρ = a) ↔ IsNRepresentableDensity n ρ)) ∧
    ∀ v, IsDualPotential v →
      ((dftEnergy q n v : ℝ) : EReal) =
        ⨅ (ρ : Position → ℝ) (_ : IsNRepresentableDensity n ρ),
          liebFunctional q n ρ + ((∫ x, v x * ρ x : ℝ) : EReal)

/-- Lieb's duality theorem, part 3. For `ρ ∈ 𝓘_N`, `F_L(ρ)` is the minimum of `Tr(H₀ Γ)` over
`N`-electron density matrices `Γ` with density `ρ_Γ = ρ`, and the minimum is attained. In
particular `F_L ≤ F_LL`, and `F_L` is the largest convex, weakly lower semicontinuous
functional on `X` below the pure-state Levy–Lieb functional `F_LL`.

Sources: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of
Quantum Chemistry 24 (1983), no. 3, 243–277, https://doi.org/10.1002/qua.560240302;
M. Levy, *Universal variational functionals of electron densities, first-order density
matrices, and natural spin-orbitals and solution of the v-representability problem*,
Proceedings of the National Academy of Sciences 76 (1979), no. 12, 6062–6065,
https://doi.org/10.1073/pnas.76.12.6062. -/
public theorem_wanted liebFunctional_eq_min_density_matrix (q n : ℕ) (hq : 1 ≤ q) :
    (∀ ρ, IsNRepresentableDensity n ρ →
      (∃ p Ψ G, IsMixedState q n p Ψ G ∧
        (fun x => ∑' j, p j * stateDensity (Ψ j) x) =ᵐ[volume] ρ ∧
        liebFunctional q n ρ = ((∑' j, p j * manyBodyEnergy 0 0 (Ψ j) (G j) : ℝ) : EReal)) ∧
      ∀ p Ψ G, IsMixedState q n p Ψ G →
        (fun x => ∑' j, p j * stateDensity (Ψ j) x) =ᵐ[volume] ρ →
        liebFunctional q n ρ ≤ ((∑' j, p j * manyBodyEnergy 0 0 (Ψ j) (G j) : ℝ) : EReal)) ∧
    (∀ ρ, IsDensitySpaceElement ρ → liebFunctional q n ρ ≤ levyLiebFunctional q n ρ) ∧
    ∀ F : (Position → ℝ) → EReal, IsConvexOnDensitySpace F → IsWeakSeqLowerSemicontinuous F →
      (∀ ρ, IsDensitySpaceElement ρ → F ρ ≤ levyLiebFunctional q n ρ) →
      ∀ ρ, IsDensitySpaceElement ρ → F ρ ≤ liebFunctional q n ρ

end WantedExt.Chemistry.ElectronicStructure
