/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Fold-change detection in a two-cluster chemotaxis model

The chemotaxis pathway of *Rhodobacter sphaeroides* has a membrane receptor cluster that senses
the external ligand `L` and a cytoplasmic cluster that senses an internal signal `L̃`, obtained
from `L` by a linear filter. Hamadeh, Ingalls and Sontag model the receptor activities by a
Monod–Wyman–Changeux model in the intermediate ligand range, where the activity of a cluster with
methylation level `m` is `1 / (1 + exp(α (m₀ - m)) L / K_I)`. Under a linear filter for the
internal signal, a unique steady state for each constant input and unique solutions, the system
shows fold-change detection: started at steady state, its activities do not change when the input
is multiplied by a positive constant. -/

@[expose] public section

open MeasureTheory

namespace WantedExt.Biology.FoldChangeDetectionChemotaxisWanted

/-- The receptor activity of a cluster with methylation level `m` exposed to ligand level `L`, in
the intermediate-range approximation of the Monod–Wyman–Changeux model:
`1 / (1 + exp(α (m₀ - m)) L / K_I)`, for the methylation sensitivity `α`, the reference
methylation level `m₀` and the dissociation constant `K_I` of ligand and inactive receptors. -/
noncomputable def approxActivity (α m₀ KI m L : ℝ) : ℝ :=
  1 / (1 + Real.exp (α * (m₀ - m)) * (L / KI))

/-- The data of the two-cluster chemotaxis model. The membrane cluster has methylation sensitivity
`α`, reference level `m₀` and dissociation constant `KI`, and the cytoplasmic cluster `αTilde`,
`m₀Tilde` and `KITilde`. The methylation levels evolve by `F` and `FTilde`, the phosphorylation
network `x ∈ ℝᵏ` by `H`, and the state `ξ ∈ ℝⁿ` of the linear filter of Assumption 1 by `A`, `B`,
`C`, `D` and the exponent `ν`, with the internal cell signal `u(x, a)`. -/
structure TwoClusterModel (k n : ℕ) (W WTilde : Type*) where
  /-- The methylation sensitivity `α` of the membrane cluster. -/
  α : ℝ
  /-- The reference methylation level `m₀` of the membrane cluster. -/
  m₀ : ℝ
  /-- The dissociation constant `K_I` of ligand and inactive membrane receptors. -/
  KI : ℝ
  /-- The methylation sensitivity `α̃` of the cytoplasmic cluster. -/
  αTilde : ℝ
  /-- The reference methylation level `m̃₀` of the cytoplasmic cluster. -/
  m₀Tilde : ℝ
  /-- The dissociation constant `K̃_I` of internal signal and inactive cytoplasmic receptors. -/
  KITilde : ℝ
  /-- The methylation rate `F(a, w)` of the membrane cluster. -/
  F : ℝ → W → ℝ
  /-- The methylation rate `F̃(ã, w̃)` of the cytoplasmic cluster. -/
  FTilde : ℝ → WTilde → ℝ
  /-- The signal `w(x)` of the phosphorylated proteins acting on the membrane cluster. -/
  w : (Fin k → ℝ) → W
  /-- The signal `w̃(x)` of the phosphorylated proteins acting on the cytoplasmic cluster. -/
  wTilde : (Fin k → ℝ) → WTilde
  /-- The vector field `H(x, a, ã)` of the phosphotransfer network. -/
  H : (Fin k → ℝ) → ℝ → ℝ → (Fin k → ℝ)
  /-- The state matrix `A` of the linear filter. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The input gain `B(u)` of the linear filter. -/
  B : ℝ → Fin n → ℝ
  /-- The output row `C` of the linear filter. -/
  C : Fin n → ℝ
  /-- The feedthrough `D(u)` of the linear filter. -/
  D : ℝ → ℝ
  /-- The exponent `ν` of the ligand input of the linear filter. -/
  ν : ℝ
  /-- The internal cell signal `u(x, a)`. -/
  u : (Fin k → ℝ) → ℝ → ℝ

/-- A state of the two-cluster model: the methylation levels `m` and `m̃` of the two clusters, the
phosphorylated protein concentrations `x` and the state `ξ` of the linear filter. -/
structure State (k n : ℕ) where
  /-- The methylation level `m` of the membrane cluster. -/
  m : ℝ
  /-- The methylation level `m̃` of the cytoplasmic cluster. -/
  mTilde : ℝ
  /-- The phosphorylated protein concentrations `x`. -/
  x : Fin k → ℝ
  /-- The state `ξ` of the linear filter. -/
  ξ : Fin n → ℝ

namespace TwoClusterModel

variable {k n : ℕ} {W WTilde : Type*} (M : TwoClusterModel k n W WTilde)

/-- The membrane activity `a = G(m, L)` at the state `s` and external ligand level `L`. -/
noncomputable def activity (s : State k n) (L : ℝ) : ℝ :=
  approxActivity M.α M.m₀ M.KI s.m L

/-- The internal signal `L̃ = C ξ + D(u(x, a)) L^ν` of Assumption 1. -/
noncomputable def internalSignal (s : State k n) (L : ℝ) : ℝ :=
  M.C ⬝ᵥ s.ξ + M.D (M.u s.x (M.activity s L)) * L ^ M.ν

/-- The cytoplasmic activity `ã = G̃(m̃, L̃)` at the state `s` and external ligand level `L`. -/
noncomputable def activityTilde (s : State k n) (L : ℝ) : ℝ :=
  approxActivity M.αTilde M.m₀Tilde M.KITilde s.mTilde (M.internalSignal s L)

/-- The rate `ṁ = F(a, w(x))`. -/
noncomputable def rateM (s : State k n) (L : ℝ) : ℝ :=
  M.F (M.activity s L) (M.w s.x)

/-- The rate `m̃̇ = F̃(ã, w̃(x))`. -/
noncomputable def rateMTilde (s : State k n) (L : ℝ) : ℝ :=
  M.FTilde (M.activityTilde s L) (M.wTilde s.x)

/-- The rate `ẋ = H(x, a, ã)`. -/
noncomputable def rateX (s : State k n) (L : ℝ) : Fin k → ℝ :=
  M.H s.x (M.activity s L) (M.activityTilde s L)

/-- The rate `ξ̇ = A ξ + B(u(x, a)) L^ν`. -/
noncomputable def rateξ (s : State k n) (L : ℝ) : Fin n → ℝ :=
  M.A.mulVec s.ξ + (L ^ M.ν) • M.B (M.u s.x (M.activity s L))

/-- `s` is a steady state for the constant ligand level `ℓ`: every rate vanishes. -/
def IsSteadyState (ℓ : ℝ) (s : State k n) : Prop :=
  M.rateM s ℓ = 0 ∧ M.rateMTilde s ℓ = 0 ∧ M.rateX s ℓ = 0 ∧ M.rateξ s ℓ = 0

/-- Assumption 2: for every constant ligand level `ℓ > 0` the system has exactly one steady
state. -/
def HasUniqueSteadyStates : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ∃! s : State k n, M.IsSteadyState ℓ s

/-- `X` solves the system on `[0, ∞)` for the ligand input `L`, in integral form: for every
`t ≥ 0`, each rate along `X` is integrable on `[0, t]` and each component of `X t` is its value at
`0` plus the integral of its rate over `[0, t]`. -/
def IsSolution (L : ℝ → ℝ) (X : ℝ → State k n) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => M.rateM (X s) (L s)) volume 0 t ∧
    IntervalIntegrable (fun s => M.rateMTilde (X s) (L s)) volume 0 t ∧
    IntervalIntegrable (fun s => M.rateX (X s) (L s)) volume 0 t ∧
    IntervalIntegrable (fun s => M.rateξ (X s) (L s)) volume 0 t ∧
    (X t).m = (X 0).m + ∫ s in (0 : ℝ)..t, M.rateM (X s) (L s) ∧
    (X t).mTilde = (X 0).mTilde + ∫ s in (0 : ℝ)..t, M.rateMTilde (X s) (L s) ∧
    (X t).x = (X 0).x + ∫ s in (0 : ℝ)..t, M.rateX (X s) (L s) ∧
    (X t).ξ = (X 0).ξ + ∫ s in (0 : ℝ)..t, M.rateξ (X s) (L s)

/-- `X` is the unique solution of the system for the ligand input `L` from its initial state: it
is a solution, and every solution `Z` for `L` with `Z 0 = X 0` agrees with `X` at all times
`t ≥ 0`. -/
def IsUniqueSolution (L : ℝ → ℝ) (X : ℝ → State k n) : Prop :=
  M.IsSolution L X ∧ ∀ Z : ℝ → State k n, M.IsSolution L Z → Z 0 = X 0 → ∀ t, 0 ≤ t → Z t = X t

end TwoClusterModel

/-- **Fold-change detection in a two-cluster chemotaxis model.** Consider the two-cluster model of
*R. sphaeroides* chemotaxis, with receptor activities `a = G(m, L)` and `ã = G̃(m̃, L̃)` given
by the intermediate-range approximation `G(m, L) = 1 / (1 + exp(α (m₀ - m)) L / K_I)` of the
Monod–Wyman–Changeux model, with `α ≠ 0`, `α̃ ≠ 0`, `K_I > 0` and `K̃_I > 0`, and with the
internal signal `L̃ = C ξ + D(u(x, a)) L^ν` obtained from `ξ̇ = A ξ + B(u(x, a)) L^ν`
(Assumption 1). Suppose that the system has a unique steady state for each constant ligand level
`ℓ > 0` (Assumption 2). Let `L(t) > 0` be a ligand input and `p > 0`. If `X` solves the system
for `L` from the steady state for `L(0)`, and `Y` is the unique solution for `p L` from the
steady state for `p L(0)`, then at every time `t ≥ 0` the two activities and the phosphorylated
protein concentrations of `Y` equal those of `X`. That is, the system shows fold-change detection
in `a` and `ã`, and therefore in every phosphorylated protein and in any function of them, such
as the flagellar response.

The theorem is stated for the system whose activities are given by the intermediate-range
approximation exactly, for every positive input. The source's ranges `K_I ≪ L ≪ K_A` and
`K̃_I ≪ L̃ ≪ K̃_A` are where this approximates the Monod–Wyman–Changeux activity
`1 / (1 + exp(α (m₀ - m)) (1 + L / K_I) / (1 + L / K_A))`; they do not enter the approximated
system.

The hypotheses `α ≠ 0`, `α̃ ≠ 0`, `K_I > 0` and `K̃_I > 0` are kept to match the source and are
not needed. The source takes `α = α̃ = 2`; its proof uses only `α ≠ 0` and `α̃ ≠ 0`, and
Assumption 2 already forces these: if `α = 0`, no rate depends on `m`, so shifting `m` in a
steady state gives another one. `K_I` and `K̃_I` are the source's positive dissociation constants;
the result holds without their positivity, as the activity identities the proof uses hold for
every `K_I` and `K̃_I`.

The source writes the system with time derivatives and treats its trajectory as determined by the
input and the initial state. Here solutions are taken in integral form, which allows piecewise
continuous inputs such as step changes, and that determinacy is the hypothesis that `Y` is the
unique solution for the scaled input from its initial state.

Source: A. Hamadeh, B. Ingalls and E. D. Sontag, "Transient dynamic phenotypes as criteria for
model discrimination: fold-change detection in Rhodobacter sphaeroides chemotaxis", Journal of
The Royal Society Interface 10 (2013), 20120935, https://doi.org/10.1098/rsif.2012.0935;
numbering of arXiv:1204.1941v1: system (3), approximation (6), Assumption 1, Definition 1,
Assumption 2 and Theorem 1. In the journal version these are system (1.3), approximation (1.6),
Assumption A.1, the definition of Section 2 and Theorem A.2. -/
theorem_wanted foldChangeDetection {k n : ℕ} {W WTilde : Type*}
    (M : TwoClusterModel k n W WTilde) (_hα : M.α ≠ 0) (_hαTilde : M.αTilde ≠ 0)
    (_hKI : 0 < M.KI) (_hKITilde : 0 < M.KITilde) (hsteady : M.HasUniqueSteadyStates)
    (L : ℝ → ℝ) (hL : ∀ t, 0 ≤ t → 0 < L t) (p : ℝ) (hp : 0 < p)
    (X Y : ℝ → State k n) (hX : M.IsSolution L X) (hX0 : M.IsSteadyState (L 0) (X 0))
    (hY : M.IsUniqueSolution (fun t => p * L t) Y) (hY0 : M.IsSteadyState (p * L 0) (Y 0))
    (t : ℝ) (ht : 0 ≤ t) :
    M.activity (Y t) (p * L t) = M.activity (X t) (L t) ∧
      M.activityTilde (Y t) (p * L t) = M.activityTilde (X t) (L t) ∧
      (Y t).x = (X t).x

end WantedExt.Biology.FoldChangeDetectionChemotaxisWanted
