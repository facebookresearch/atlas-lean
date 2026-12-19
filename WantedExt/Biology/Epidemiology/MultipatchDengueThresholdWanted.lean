/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Disease-free threshold of a multipatch host-vector dengue model

Phaijoo and Gurung's SEIR-SEI dengue model has human movement between finitely many patches,
no mosquito movement, and patchwise mosquito parameters that may depend on temperature. This
module records the full model, its unique disease-free equilibrium, its next-generation matrices,
and the disease-free threshold theorem. When movement vanishes, it also records the reduction of
the basic reproduction number to the largest isolated-patch reproduction number.

## Reference

* G. R. Phaijoo and D. B. Gurung, "Modeling impact of temperature and human movement on the
  persistence of dengue disease", *Computational and Mathematical Methods in Medicine* (2017),
  Article 1747134, equations (2)--(15) and Theorems 1--2,
  https://doi.org/10.1155/2017/1747134.
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace WantedExt.Biology.Epidemiology.MultipatchDengueThresholdWanted

open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Model parameters on the patch type `ι`. Movement matrices use the convention that
`m i j` is the rate from patch `j` to patch `i`. -/
structure Params (ι : Type*) where
  /-- Human recruitment `Aᵢʰ`. -/
  Ah : ι → ℝ
  /-- Mosquito recruitment `Aᵢᵛ`. -/
  Av : ι → ℝ
  /-- Human natural death `dᵢʰ`. -/
  dh : ι → ℝ
  /-- Mosquito death `dᵢᵛ`. -/
  dv : ι → ℝ
  /-- Human incubation rate `νᵢʰ`. -/
  nuh : ι → ℝ
  /-- Mosquito incubation rate `νᵢᵛ`. -/
  nuv : ι → ℝ
  /-- Human recovery rate `γᵢʰ`. -/
  gammah : ι → ℝ
  /-- Mosquito biting rate `bᵢ`. -/
  bite : ι → ℝ
  /-- Vector-to-human transmission probability `βᵢʰ`. -/
  betah : ι → ℝ
  /-- Human-to-vector transmission probability `βᵢᵛ`. -/
  betav : ι → ℝ
  /-- Movement rates of susceptible humans. -/
  mS : Matrix ι ι ℝ
  /-- Movement rates of exposed humans. -/
  mE : Matrix ι ι ℝ
  /-- Movement rates of infectious humans. -/
  mI : Matrix ι ι ℝ
  /-- Movement rates of recovered humans. -/
  mR : Matrix ι ι ℝ

/-- State coordinates: human `(S, E, I, R)` followed by mosquito `(S, E, I)`, at every patch. -/
abbrev State (ι : Type*) := (Fin 4 ⊕ Fin 3) → ι → ℝ

/-- Total human population `Nᵢʰ = Sᵢʰ + Eᵢʰ + Iᵢʰ + Rᵢʰ`. -/
def hostTotal (x : State ι) (i : ι) : ℝ := ∑ c : Fin 4, x (.inl c) i

/-- Net movement into patch `i`: `∑ⱼ mᵢⱼ yⱼ - (∑ⱼ mⱼᵢ) yᵢ`. -/
def movement (m : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, m i j * y j - (∑ j, m j i) * y i

/-- A state is disease-free when all exposed, infectious, and recovered coordinates vanish. -/
def IsDiseaseFree (x : State ι) : Prop :=
  (∀ i, x (.inl 1) i = 0) ∧ (∀ i, x (.inl 2) i = 0) ∧
    (∀ i, x (.inl 3) i = 0) ∧ (∀ i, x (.inr 1) i = 0) ∧
    ∀ i, x (.inr 2) i = 0

/-- Movement-plus-exit matrix for a human compartment. -/
def movementExitMatrix (m : Matrix ι ι ℝ) (exit : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => exit i + ∑ j, m j i) - m

/-- Infected coordinates `(Eʰ, Eᵛ, Iʰ, Iᵛ)`. -/
abbrev Infected (ι : Type*) := (ι ⊕ ι) ⊕ (ι ⊕ ι)

namespace Params

/-- Source assumptions: recruitment, death, incubation, and recovery are positive; biting,
transmission, and off-patch movement rates are nonnegative; movement matrices have zero
diagonal. -/
structure Admissible (P : Params ι) : Prop where
  Ah_pos : ∀ i, 0 < P.Ah i
  Av_pos : ∀ i, 0 < P.Av i
  dh_pos : ∀ i, 0 < P.dh i
  dv_pos : ∀ i, 0 < P.dv i
  nuh_pos : ∀ i, 0 < P.nuh i
  nuv_pos : ∀ i, 0 < P.nuv i
  gammah_pos : ∀ i, 0 < P.gammah i
  bite_nonneg : ∀ i, 0 ≤ P.bite i
  betah_nonneg : ∀ i, 0 ≤ P.betah i
  betav_nonneg : ∀ i, 0 ≤ P.betav i
  mS_nonneg : ∀ i j, 0 ≤ P.mS i j
  mE_nonneg : ∀ i j, 0 ≤ P.mE i j
  mI_nonneg : ∀ i j, 0 ≤ P.mI i j
  mR_nonneg : ∀ i j, 0 ≤ P.mR i j
  mS_diag : ∀ i, P.mS i i = 0
  mE_diag : ∀ i, P.mE i i = 0
  mI_diag : ∀ i, P.mI i i = 0
  mR_diag : ∀ i, P.mR i i = 0

/-- Vector-to-human incidence in patch `i`. -/
noncomputable def hostIncidence (P : Params ι) (x : State ι) (i : ι) : ℝ :=
  P.bite i * P.betah i / hostTotal x i * x (.inl 0) i * x (.inr 2) i

/-- Human-to-vector incidence in patch `i`. -/
noncomputable def vectorIncidence (P : Params ι) (x : State ι) (i : ι) : ℝ :=
  P.bite i * P.betav i / hostTotal x i * x (.inr 0) i * x (.inl 2) i

/-- Human part of the multipatch SEIR-SEI field in the order `(S, E, I, R)`. -/
noncomputable def hostField (P : Params ι) (x : State ι) (i : ι) : Fin 4 → ℝ :=
  ![P.Ah i - P.hostIncidence x i + movement P.mS (x (.inl 0)) i - P.dh i * x (.inl 0) i,
    P.hostIncidence x i + movement P.mE (x (.inl 1)) i -
      (P.nuh i + P.dh i) * x (.inl 1) i,
    P.nuh i * x (.inl 1) i + movement P.mI (x (.inl 2)) i -
      (P.gammah i + P.dh i) * x (.inl 2) i,
    P.gammah i * x (.inl 2) i + movement P.mR (x (.inl 3)) i -
      P.dh i * x (.inl 3) i]

/-- Mosquito part of the multipatch SEIR-SEI field in the order `(S, E, I)`. -/
noncomputable def vectorField (P : Params ι) (x : State ι) (i : ι) : Fin 3 → ℝ :=
  ![P.Av i - P.vectorIncidence x i - P.dv i * x (.inr 0) i,
    P.vectorIncidence x i - (P.nuv i + P.dv i) * x (.inr 1) i,
    P.nuv i * x (.inr 1) i - P.dv i * x (.inr 2) i]

/-- The full model vector field. -/
noncomputable def field (P : Params ι) (x : State ι) : State ι :=
  Sum.elim (fun c i => P.hostField x i c) (fun c i => P.vectorField x i c)

/-- `diag(dᵢʰ + ∑ⱼ mⱼᵢˢ) - Mˢ`, the susceptible-human matrix at the DFE. -/
def susceptibleMatrix (P : Params ι) : Matrix ι ι ℝ :=
  diagonal (fun i => P.dh i + ∑ j, P.mS j i) - P.mS

/-- Susceptible humans at the DFE: `Sʰ* = X⁻¹ Aʰ`. -/
noncomputable def susceptibleHostDFE (P : Params ι) : ι → ℝ :=
  P.susceptibleMatrix⁻¹ *ᵥ P.Ah

/-- Susceptible mosquitoes at the DFE: `Sᵛ* = Aᵛ / dᵛ`. -/
noncomputable def susceptibleVectorDFE (P : Params ι) (i : ι) : ℝ := P.Av i / P.dv i

/-- The disease-free equilibrium: only susceptible humans and mosquitoes are nonzero. -/
noncomputable def dfe (P : Params ι) : State ι :=
  Sum.elim ![P.susceptibleHostDFE, 0, 0, 0] ![P.susceptibleVectorDFE, 0, 0]

/-- New infections from infectious mosquitoes to exposed humans. -/
noncomputable def hostFromVector (P : Params ι) : Matrix ι ι ℝ :=
  diagonal fun i => P.bite i * P.betah i * P.susceptibleHostDFE i /
    P.susceptibleHostDFE i

/-- New infections from infectious humans to exposed mosquitoes. -/
noncomputable def vectorFromHost (P : Params ι) : Matrix ι ι ℝ :=
  diagonal fun i => P.bite i * P.betav i * P.susceptibleVectorDFE i /
    P.susceptibleHostDFE i

/-- The new-infection matrix `F` in the order `(Eʰ, Eᵛ, Iʰ, Iᵛ)`. -/
noncomputable def newInfectionMatrix (P : Params ι) :
    Matrix (Infected ι) (Infected ι) ℝ :=
  fromBlocks 0 (fromBlocks 0 P.hostFromVector P.vectorFromHost 0) 0 0

/-- Transfer matrix for the exposed human and mosquito blocks. -/
def exposedTransfer (P : Params ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (movementExitMatrix P.mE (fun i => P.nuh i + P.dh i)) 0 0
    (diagonal fun i => P.nuv i + P.dv i)

/-- Progression from exposed to infectious humans and mosquitoes. -/
def progression (P : Params ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (-diagonal P.nuh) 0 0 (-diagonal P.nuv)

/-- Transfer matrix for the infectious human and mosquito blocks. -/
def infectiousTransfer (P : Params ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (movementExitMatrix P.mI (fun i => P.gammah i + P.dh i)) 0 0
    (diagonal P.dv)

/-- The transition matrix `V` in the order `(Eʰ, Eᵛ, Iʰ, Iᵛ)`. -/
def transferMatrix (P : Params ι) : Matrix (Infected ι) (Infected ι) ℝ :=
  fromBlocks P.exposedTransfer 0 P.progression P.infectiousTransfer

/-- The basic reproduction number `R₀ = ρ(F V⁻¹)`. -/
noncomputable def R0 (P : Params ι) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix P.transferMatrix

/-- Squared reproduction number of patch `i` when patches are isolated:
`R₀ᵢ² = bᵢ² βᵢʰ βᵢᵛ νᵢʰ νᵢᵛ Sᵢʰ* Sᵢᵛ* /
(dᵢᵛ (Sᵢʰ*)² (γᵢʰ + dᵢʰ) (νᵢʰ + dᵢʰ) (νᵢᵛ + dᵢᵛ))`. -/
noncomputable def isolatedR0Sq (P : Params ι) (i : ι) : ℝ :=
  P.bite i ^ 2 * P.betah i * P.betav i * P.nuh i * P.nuv i *
      P.susceptibleHostDFE i * P.susceptibleVectorDFE i /
    (P.dv i * P.susceptibleHostDFE i ^ 2 * (P.gammah i + P.dh i) *
      (P.nuh i + P.dh i) * (P.nuv i + P.dv i))

/-- Reproduction number of an isolated patch. -/
noncomputable def isolatedR0 (P : Params ι) (i : ι) : ℝ := Real.sqrt (P.isolatedR0Sq i)

/-- All four human movement matrices vanish. -/
def HasNoMovement (P : Params ι) : Prop := P.mS = 0 ∧ P.mE = 0 ∧ P.mI = 0 ∧ P.mR = 0

/-- Local asymptotic stability, together with a forward solution on all of `[0, ∞)` from
every sufficiently close initial state. -/
def IsLocallyAsymptoticallyStable (P : Params ι) (xstar : State ι) : Prop :=
  (∃ δ > 0, ∀ x₀ : State ι, ‖x₀ - xstar‖ < δ →
    ∃ x : ℝ → State ι, IsForwardSolution P.field x ∧ x 0 = x₀) ∧
  IsLyapunovStable P.field xstar ∧
  ∃ δ > 0, ∀ x, IsForwardSolution P.field x → ‖x 0 - xstar‖ < δ →
    Tendsto x atTop (𝓝 xstar)

end Params

open Params

/-- **Disease-free equilibrium and threshold of the multipatch dengue model.** For admissible
parameters on a finite nonempty set of patches:

1. `X = susceptibleMatrix P` is a nonsingular M-matrix, the disease-free equilibrium has
   `Sʰ* = X⁻¹ Aʰ > 0` and `Sᵛ* = Aᵛ / dᵛ > 0`, and it is the unique disease-free equilibrium.
2. The matrices `F = newInfectionMatrix P` and `V = transferMatrix P` are the new-infection and
   transition matrices in the order `(Eʰ, Eᵛ, Iʰ, Iᵛ)`; `F` is entrywise nonnegative and `V` is a
   nonsingular M-matrix. The basic reproduction number is `R₀ = ρ(F V⁻¹)`. Moreover, `F - V` is
   Hurwitz exactly when `R₀ < 1`, and it has an eigenvalue with positive real part exactly when
   `R₀ > 1`.
3. If `R₀ < 1`, the DFE is locally asymptotically stable among forward solutions defined on all
   `t ≥ 0`, and every sufficiently close initial state has such a solution. If `R₀ > 1`, the DFE
   is not Lyapunov stable among those solutions.
4. With no human movement, `R₀` is the maximum of the isolated-patch reproduction numbers, with
   `R₀ᵢ² = bᵢ² βᵢʰ βᵢᵛ νᵢʰ νᵢᵛ Sᵢʰ* Sᵢᵛ* /
   (dᵢᵛ (Sᵢʰ*)² (γᵢʰ + dᵢʰ) (νᵢʰ + dᵢʰ) (νᵢᵛ + dᵢᵛ))`.

Source: G. R. Phaijoo and D. B. Gurung, "Modeling impact of temperature and human movement on the
persistence of dengue disease", *Computational and Mathematical Methods in Medicine* (2017),
Article 1747134, equations (2)--(15) and Theorems 1--2,
https://doi.org/10.1155/2017/1747134. The spectral converses use P. van den Driessche and
J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models
of disease transmission", *Mathematical Biosciences* 180 (2002),
https://doi.org/10.1016/S0025-5564(02)00108-6. The first source does not prove the
no-movement maximum: it gives only the two-patch formula (14)--(15), which reduces to
`max(R₀₁, R₀₂)` when all movement rates vanish; the last clause records the
finite-patch extension. -/
theorem_wanted diseaseFree_and_threshold [Nonempty ι] (P : Params ι) (hP : P.Admissible) :
    P.susceptibleMatrix.IsNonsingularMMatrix ∧
    (∀ i, 0 < P.susceptibleHostDFE i) ∧
    (∀ i, 0 < P.susceptibleVectorDFE i) ∧
    P.field P.dfe = 0 ∧
    (∀ x : State ι, IsDiseaseFree x → P.field x = 0 → x = P.dfe) ∧
    (∀ i j, 0 ≤ P.newInfectionMatrix i j) ∧
    P.transferMatrix.IsNonsingularMMatrix ∧
    ((P.newInfectionMatrix - P.transferMatrix).IsHurwitz ↔ P.R0 < 1) ∧
    ((∃ μ ∈ spectrum ℂ ((P.newInfectionMatrix - P.transferMatrix).map
      (algebraMap ℝ ℂ)), 0 < μ.re) ↔ 1 < P.R0) ∧
    (P.R0 < 1 → P.IsLocallyAsymptoticallyStable P.dfe) ∧
    (1 < P.R0 → ¬ IsLyapunovStable P.field P.dfe) ∧
    (P.HasNoMovement → P.R0 = univ.sup' univ_nonempty P.isolatedR0)

end WantedExt.Biology.Epidemiology.MultipatchDengueThresholdWanted
