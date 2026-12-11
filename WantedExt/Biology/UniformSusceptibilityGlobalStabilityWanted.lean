/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Biology.UniformSusceptibilityGlobalStabilityWanted

open Filter Topology

/-- Parameters of the epidemic model with one uniformly susceptible class and finitely many
post-infection classes. Column `j` of `M` records outflow from class `j`; its off-diagonal
entry `M i j` is minus the transfer rate from `j` to `i`. -/
structure Params (ι : Type*) where
  recruit : ℝ
  deathS : ℝ
  death : ι → ℝ
  beta : ι → ℝ
  p : ι → ℝ
  M : Matrix ι ι ℝ

namespace Params

/-- A path of post-infection transfers from class `j` to class `i`, allowing a path of
length zero. -/
def TransferReachable {ι : Type*} (P : Params ι) (j i : ι) : Prop :=
  Relation.ReflTransGen (fun a b => a ≠ b ∧ P.M b a < 0) j i

/-- The model hypotheses: recruitment `Π > 0`, death rates `μ_S > 0` and `μ_j > 0`,
transmission rates `β_j ≥ 0` with some `β_j > 0`, entry proportions `p_j ≥ 0` with
`∑_j p_j = 1`, column sums `∑_i M_ij = μ_j`, `M` a non-singular M-matrix, and every class `i`
reachable by post-infection transfers from some class `j` with `p_j > 0`. The column sums and
the nonpositive off-diagonal entries give `M_jj = μ_j + ∑_{i ≠ j} m_ij`, where `m_ij = -M_ij` off
the diagonal; irreducibility of `M` is not required. -/
structure Admissible {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Params ι) : Prop where
  recruit_pos : 0 < P.recruit
  deathS_pos : 0 < P.deathS
  death_pos : ∀ j, 0 < P.death j
  beta_nonneg : ∀ j, 0 ≤ P.beta j
  beta_pos : ∃ j, 0 < P.beta j
  p_nonneg : ∀ j, 0 ≤ P.p j
  p_sum : ∑ j, P.p j = 1
  column_sum : ∀ j, ∑ i, P.M i j = P.death j
  nonsingularMMatrix : P.M.IsNonsingularMMatrix
  reachable : ∀ i, ∃ j, 0 < P.p j ∧ P.TransferReachable j i

/-- The force of infection `λ = βᵀ x`. -/
noncomputable def force {ι : Type*} [Fintype ι] (P : Params ι) (x : ι → ℝ) : ℝ :=
  dotProduct P.beta x

/-- The model `S' = Π - μ_S S - λ S`, `x' = λ S p - M x`, without return to `S`. -/
noncomputable def field {ι : Type*} [Fintype ι] (P : Params ι)
    (z : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (P.recruit - P.deathS * z.1 - P.force z.2 * z.1,
    fun j => P.force z.2 * z.1 * P.p j - P.M.mulVec z.2 j)

/-- The basic reproduction number `R₀ = (Π / μ_S) βᵀ M⁻¹ p`. -/
noncomputable def R0 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Params ι) : ℝ :=
  P.recruit / P.deathS * dotProduct P.beta (P.M⁻¹.mulVec P.p)

/-- The disease-free equilibrium `(Π / μ_S, 0)`. -/
noncomputable def diseaseFree {ι : Type*} (P : Params ι) : ℝ × (ι → ℝ) :=
  (P.recruit / P.deathS, 0)

/-- Initial states that can eventually transmit: some populated post-infection class can
reach a class with positive transmission rate. This includes latent infections with zero
initial force of infection, and excludes populations confined to classes that never transmit.
Positive recruitment permits subsequent transmission even if initially `S = 0`. -/
def CanTransmit {ι : Type*} (P : Params ι) (z : ℝ × (ι → ℝ)) : Prop :=
  ∃ j i, 0 < z.2 j ∧ P.TransferReachable j i ∧ 0 < P.beta i

end Params

/-- The closed nonnegative state space of the epidemic model. -/
def Nonnegative {ι : Type*} (z : ℝ × (ι → ℝ)) : Prop :=
  0 ≤ z.1 ∧ ∀ j, 0 ≤ z.2 j

/-- Lyapunov stability relative to the nonnegative state space and attraction of every
forward integral curve whose initial state belongs to the basin `A`. Derivatives at time zero
are taken within `[0, ∞)`. -/
def GloballyStable {ι : Type*} [Fintype ι] (P : Params ι)
    (A : Set (ℝ × (ι → ℝ))) (e : ℝ × (ι → ℝ)) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → ℝ × (ι → ℝ),
    IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) → Nonnegative (z 0) →
      dist (z 0) e < δ → ∀ t, 0 ≤ t → dist (z t) e < ε) ∧
    ∀ z : ℝ → ℝ × (ι → ℝ), IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) →
      Nonnegative (z 0) → z 0 ∈ A → Tendsto z atTop (𝓝 e)

/-- **Sharp global threshold for uniform susceptibility.** For finitely many nonempty
post-infection classes and admissible parameters, `R₀ > 0` and every nonnegative initial state
has a solution for all nonnegative times that stays nonnegative. If `R₀ ≤ 1`, including equality,
the disease-free equilibrium is globally asymptotically stable. If `R₀ > 1`, there is exactly one
endemic equilibrium in the nonnegative state space, all of its coordinates are positive, it is
Lyapunov stable, and it attracts every nonnegative initial state from which transmission can
eventually occur. The finite indexing and the basin are made explicit; reachability from the
susceptible class, rather than irreducibility of the transfer matrix, is assumed.

Source: D. J. D. Earn and C. C. McCluskey, "Global stability of epidemic models with uniform
susceptibility", Proceedings of the National Academy of Sciences 122(49) (2025), e2510156122,
model (eq:ODE)–(eq:PITmatrix), Eq. (eq:Rzero), Theorems 1–2,
https://doi.org/10.1073/pnas.2510156122. -/
theorem_wanted sharp_global_threshold {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Params ι) (hP : P.Admissible) :
    0 < P.R0 ∧
      (∀ z₀ : ℝ × (ι → ℝ), Nonnegative z₀ → ∃ z : ℝ → ℝ × (ι → ℝ),
        z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) ∧
          ∀ t, 0 ≤ t → Nonnegative (z t)) ∧
      (P.R0 ≤ 1 → P.field P.diseaseFree = 0 ∧
        GloballyStable P {z | Nonnegative z} P.diseaseFree) ∧
      (1 < P.R0 → ∃ e : ℝ × (ι → ℝ),
        (0 < e.1 ∧ ∀ j, 0 < e.2 j) ∧ P.field e = 0 ∧
          (∀ e' : ℝ × (ι → ℝ), Nonnegative e' → (∃ j, 0 < e'.2 j) →
            P.field e' = 0 → e' = e) ∧
          GloballyStable P {z | Nonnegative z ∧ P.CanTransmit z} e)

end WantedExt.Biology.UniformSusceptibilityGlobalStabilityWanted
