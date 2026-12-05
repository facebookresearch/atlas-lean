/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.KTheory.CStar.K00.Functoriality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rectangular projection and nonunital coefficient-map consumers

A one-dimensional identity projection and its two-dimensional zero padding
have an explicit rectangular Murray–von Neumann witness. A nonzero common
stabilizer tests their projection-group equality. The coefficient map z ↦ (z,0)
retains a genuine projection while failing to preserve the identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Matrix
namespace ProjectionK00ConcreteConsumer
open CStarKTheory

private def unit : MatrixProjection ℂ := MatrixProjection.identity ℂ 1
private def padded : MatrixProjection ℂ :=
  MatrixProjection.blockSum unit (MatrixProjection.zero ℂ 1)
private def inclusion : CStarMatrix (Fin 2) (Fin 1) ℂ := CStarMatrix.ofMatrix !![1; 0]

private theorem inclusion_initial :
    unit.matrix = CStarMatrix.conjTranspose inclusion * inclusion := by
  apply (CStarMatrix.ofMatrix.symm).injective
  change (1 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.conjTranspose (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)) *
      (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  change (1 : ℂ) = ∑ k : Fin 2,
    star ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) k 0) *
      ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) k 0)
  rw [Fin.sum_univ_two]
  norm_num

private theorem inclusion_final :
    padded.matrix = inclusion * CStarMatrix.conjTranspose inclusion := by
  dsimp only [padded, unit, MatrixProjection.blockSum, MatrixProjection.identity,
    MatrixProjection.zero]
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change blockDiagonal (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0
      (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) =
        ∑ k : Fin 1, inclusion 0 k * star (inclusion 0 k)
    rw [blockDiagonal_castAdd_castAdd, Fin.sum_univ_one]
    norm_num [inclusion, CStarMatrix.ofMatrix_apply]
  · change blockDiagonal (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0
      (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) =
        ∑ k : Fin 1, inclusion 0 k * star (inclusion 1 k)
    rw [blockDiagonal_castAdd_natAdd, Fin.sum_univ_one]
    norm_num [inclusion, CStarMatrix.ofMatrix_apply]
  · change blockDiagonal (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0
      (Fin.natAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) =
        ∑ k : Fin 1, inclusion 1 k * star (inclusion 0 k)
    rw [blockDiagonal_natAdd_castAdd, Fin.sum_univ_one]
    norm_num [inclusion, CStarMatrix.ofMatrix_apply]
  · change blockDiagonal (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0
      (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) =
        ∑ k : Fin 1, inclusion 1 k * star (inclusion 1 k)
    rw [blockDiagonal_natAdd_natAdd, Fin.sum_univ_one]
    norm_num [inclusion, CStarMatrix.ofMatrix_apply]

private theorem rectangular_equivalent :
    MatrixProjection.MurrayVonNeumannEquivalent unit padded :=
  ⟨inclusion, inclusion_initial, inclusion_final⟩

example : unit.size = 1 ∧ padded.size = 2 ∧ unit.size ≠ padded.size ∧
    inclusion 0 0 = 1 ∧ inclusion 1 0 = 0 ∧
      MatrixProjection.MurrayVonNeumannEquivalent unit padded := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rectangular_equivalent⟩
  norm_num [unit, padded, MatrixProjection.identity, MatrixProjection.blockSum,
    MatrixProjection.zero]

example : ProjectionK00.mk unit = ProjectionK00.mk padded ∧
    ∃ r : MatrixProjection ℂ, ∃ i : Fin r.size,
      r.size = 1 ∧ i.val = 0 ∧ r.matrix i i = 1 ∧
        MatrixProjection.MurrayVonNeumannEquivalent
        (MatrixProjection.blockSum unit r) (MatrixProjection.blockSum padded r) := by
  have hr := MatrixProjection.blockSum_murrayVonNeumannEquivalent rectangular_equivalent
    (MatrixProjection.murrayVonNeumannEquivalent_refl unit)
  constructor
  · exact (ProjectionK00.mk_eq_mk_iff unit padded).mpr ⟨unit, hr⟩
  · refine ⟨unit, ⟨0, by change 0 < 1; decide⟩, rfl, rfl, ?_, hr⟩
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
    rfl

private def identities : MatrixProjection ℂ := MatrixProjection.blockSum
  (MatrixProjection.identity ℂ 1) (MatrixProjection.identity ℂ 2)

private def emptyLeft : MatrixProjection ℂ :=
  MatrixProjection.blockSum (MatrixProjection.identity ℂ 0) unit
private def emptyLeftIndex : Fin emptyLeft.size := ⟨0, by change 0 < 1; decide⟩

example : MatrixProjection.identity ℂ 0 = MatrixProjection.zero ℂ 0 ∧
    identities.size = 3 ∧ identities = MatrixProjection.identity ℂ 3 ∧
      emptyLeft.matrix emptyLeftIndex emptyLeftIndex = 1 := by
  refine ⟨MatrixProjection.identity_zero ℂ, rfl, ?_, ?_⟩
  · exact MatrixProjection.blockSum_identity ℂ 1 2
  · change blockDiagonal (1 : CStarMatrix (Fin 0) (Fin 0) ℂ)
      (1 : CStarMatrix (Fin 1) (Fin 1) ℂ)
        (Fin.natAdd 0 (0 : Fin 1)) (Fin.natAdd 0 (0 : Fin 1)) = 1
    rw [blockDiagonal_natAdd_natAdd] <;> rfl

private def firstCoefficient : ℂ →⋆ₙₐ[ℂ] (ℂ × ℂ) where
  toFun z := (z, 0)
  map_zero' := rfl
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_smul' r z := by ext <;> simp
  map_star' z := by ext <;> simp

private def mapped : MatrixProjection (ℂ × ℂ) := MatrixProjection.map firstCoefficient unit
private def mappedIndex : Fin mapped.size := ⟨0, by change 0 < 1; decide⟩

example : firstCoefficient 1 = (1, 0) ∧ firstCoefficient 1 ≠ 1 ∧
    mapped.matrix mappedIndex mappedIndex = (1, 0) ∧
      ProjectionK00.map firstCoefficient (ProjectionK00.mk unit) =
        ProjectionK00.mk (MatrixProjection.map firstCoefficient unit) := by
  refine ⟨rfl, ?_, rfl, ProjectionK00.map_mk firstCoefficient unit⟩
  intro h
  have hz := congrArg Prod.snd h
  change (0 : ℂ) = 1 at hz
  exact zero_ne_one hz

end ProjectionK00ConcreteConsumer
