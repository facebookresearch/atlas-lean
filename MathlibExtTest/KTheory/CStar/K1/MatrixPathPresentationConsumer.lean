/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.KTheory.CStar.K1.UnitaryContraction
import MathlibExt.KTheory.CStar.K1.UnitaryPresentation
import Mathlib.Tactic.NormNum

/-!
# Concrete matrix paths and finite-unitary presentation relations

The scalar unitary -1 gives a two-by-two contraction with distinct endpoints.
Its actual norm-continuous path, identity endpoint and block sum yield a
concrete bracket relation. The empty size and the quotient's generator lift
are exercised using the original C-star matrix norm and the constructed group.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra

namespace MatrixPathPresentationConsumer

open CStarKTheory

local instance coefficientOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
local instance coefficientOrderedRing : StarOrderedRing ℂ :=
  CStarAlgebra.spectralOrderedRing ℂ

private abbrev Mat (n : ℕ) := CStarMatrix (Fin n) (Fin n) ℂ

private def negative : unitary (Mat 1) :=
  ⟨-1, by constructor <;> simp only [star_neg, star_one, neg_mul_neg, mul_one]⟩

private theorem negative_star : star negative = negative := by
  apply Subtype.ext
  change star (-1 : Mat 1) = -1
  simp only [star_neg, star_one]

private def negativeGenerator : UnitaryPresentation.Generator ℂ := ⟨1, negative⟩
private def paired : UnitaryPresentation.Generator ℂ :=
  UnitaryPresentation.blockSum negativeGenerator ⟨1, star negative⟩
private def contraction : C(unitInterval, unitary (Mat 2)) :=
  UnitaryContraction.path negative

private theorem contraction_start : contraction 0 = paired.2 := by
  apply Subtype.ext
  exact UnitaryContraction.path_zero negative

private theorem contraction_end : contraction 1 = 1 := by
  apply Subtype.ext
  exact UnitaryContraction.path_one negative

private theorem entry_start : (contraction 0 : Mat 2) 0 0 = -1 := by
  change (UnitaryContraction.path negative 0 : Mat 2) 0 0 = -1
  rw [UnitaryContraction.path_zero]
  change blockDiagonal (negative : Mat 1) (star (negative : Mat 1))
    (Fin.castAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1)) = -1
  rw [blockDiagonal_castAdd_castAdd] <;> rfl

private theorem entry_end : (contraction 1 : Mat 2) 0 0 = 1 := by
  rw [contraction_end] <;> rfl

example : UnitaryPresentation.classOf (UnitaryPresentation.identity (A := ℂ) 0) = 0 ∧
    (1 : Mat 0) = 0 := by
  constructor
  · exact UnitaryPresentation.classOf_identity 0
  · apply CStarMatrix.ext
    intro i j
    exact Fin.elim0 i

example : paired.1 = 2 ∧ contraction 0 = paired.2 ∧ contraction 1 = 1 ∧
    (contraction 0 : Mat 2) 0 0 = -1 ∧ (contraction 1 : Mat 2) 0 0 = 1 :=
  ⟨rfl, contraction_start, contraction_end, entry_start, entry_end⟩

example : contraction 0 ≠ contraction 1 := by
  intro h
  have hv := congrArg (fun u : unitary (Mat 2) => (u : Mat 2) 0 0) h
  rw [entry_start, entry_end] at hv
  norm_num at hv

private theorem actual_path : Joined paired.2 (1 : unitary (Mat 2)) :=
  ⟨{ toContinuousMap := contraction
     source' := contraction_start
     target' := contraction_end }⟩

example : UnitaryPresentation.classOf paired = 0 :=
  (UnitaryPresentation.classOf_path paired.2 (1 : unitary (Mat 2)) actual_path).trans
    (UnitaryPresentation.classOf_identity (A := ℂ) 2)

example : UnitaryPresentation.classOf negativeGenerator +
    UnitaryPresentation.classOf negativeGenerator = 0 := by
  have hp := (UnitaryPresentation.classOf_path paired.2
    (1 : unitary (Mat 2)) actual_path).trans
      (UnitaryPresentation.classOf_identity (A := ℂ) 2)
  have hb := UnitaryPresentation.classOf_blockSum negativeGenerator ⟨1, star negative⟩
  have hs := hb.symm.trans hp
  simpa only [negative_star, negativeGenerator] using hs

example : UnitaryPresentation.classOf
    (UnitaryPresentation.blockSum (UnitaryPresentation.identity (A := ℂ) 0)
      negativeGenerator) = UnitaryPresentation.classOf negativeGenerator := by
  rw [UnitaryPresentation.classOf_blockSum, UnitaryPresentation.classOf_identity, zero_add]

private def generatorLift :
    UnitaryPresentation.UnitaryClassGroup ℂ →+ UnitaryPresentation.UnitaryClassGroup ℂ :=
  UnitaryPresentation.lift UnitaryPresentation.classOf
    (fun u v h => UnitaryPresentation.classOf_path u v h)
    UnitaryPresentation.classOf_identity UnitaryPresentation.classOf_blockSum

example : generatorLift (UnitaryPresentation.classOf negativeGenerator) =
    UnitaryPresentation.classOf negativeGenerator :=
  UnitaryPresentation.lift_classOf (UnitaryPresentation.classOf (A := ℂ))
    (fun u v h => UnitaryPresentation.classOf_path u v h)
    (UnitaryPresentation.classOf_identity (A := ℂ))
    (UnitaryPresentation.classOf_blockSum (A := ℂ)) negativeGenerator

example : generatorLift = AddMonoidHom.id (UnitaryPresentation.UnitaryClassGroup ℂ) := by
  apply UnitaryPresentation.hom_ext
  intro u
  simpa only [generatorLift, AddMonoidHom.coe_id, id] using
    (UnitaryPresentation.lift_classOf (UnitaryPresentation.classOf (A := ℂ))
      (fun a b h => UnitaryPresentation.classOf_path a b h)
      (UnitaryPresentation.classOf_identity (A := ℂ))
      (UnitaryPresentation.classOf_blockSum (A := ℂ)) u)

end MatrixPathPresentationConsumer
