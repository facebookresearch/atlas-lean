/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociatorNaturality
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! A noninjective graded factor map erases just one of two occupied exterior coordinates. -/

noncomputable section

open scoped TensorProduct
open GradedTensorProduct

namespace MathlibExtTest.GradedTensorSupportLoss

private abbrev V := Fin 2 → ℚ
private abbrev E := ExteriorAlgebra ℚ V
private abbrev Q : QuadraticForm ℚ V := 0
private abbrev A := CliffordAlgebra.evenOdd Q
private abbrev B := GradedAlgebra.trivialGrading ℚ (ℚ × ℚ)
private abbrev T := A ᵍ⊗[ℚ] B
private abbrev generator (i : Fin 2) : E := ExteriorAlgebra.ι ℚ (Pi.single i 1)

private def erase : V →ₗ[ℚ] V where
  toFun v := Pi.single 1 (v 1)
  map_add' v w := Pi.single_add _ _ _
  map_smul' r v := by
    change Pi.single (1 : Fin 2) (r * v 1) = r • (Pi.single 1 (v 1) : V)
    ext i
    fin_cases i <;> simp

private abbrev eraseE := ExteriorAlgebra.map erase

private theorem generatorRange : (LinearMap.range (CliffordAlgebra.ι Q)).map
    eraseE.toLinearMap ≤ LinearMap.range (CliffordAlgebra.ι Q) := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨erase v, (ExteriorAlgebra.map_apply_ι erase v).symm⟩

private def eraseOdd : A →ₐᵍ[ℚ] A where
  toAlgHom := eraseE
  map_mem := by
    intro i x hx
    have preserve : (A i).map eraseE.toLinearMap ≤ A i := by
      simp only [A, CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
      refine iSup_le fun n ↦ ?_
      exact (pow_le_pow_left' generatorRange _).trans (le_iSup
        (fun j : {m : ℕ // (m : ZMod 2) = i} ↦ LinearMap.range (CliffordAlgebra.ι Q) ^ j.val) n)
    exact preserve ⟨x, hx, rfl⟩

private abbrev transported := parityMap eraseOdd (GradedAlgHom.id ℚ B)
private abbrev payload : ℚ × ℚ := (2, 3)
private abbrev lost : T := generator 0 ᵍ⊗ₜ[ℚ] payload
private abbrev retained : T := generator 1 ᵍ⊗ₜ[ℚ] payload

private theorem lostImage : transported lost = 0 := by
  change map eraseOdd (GradedAlgHom.id ℚ B) (generator 0 ᵍ⊗ₜ[ℚ] payload) = _
  rw [map_tmul]
  change ExteriorAlgebra.map erase (ExteriorAlgebra.ι ℚ (Pi.single 0 1)) ᵍ⊗ₜ[ℚ] payload = _
  rw [ExteriorAlgebra.map_apply_ι]
  have drop : erase (Pi.single 0 1) = 0 := by simp [erase]
  rw [drop, map_zero]
  simp [GradedTensorProduct.tmul]

private theorem retainedImage : transported retained = retained := by
  change map eraseOdd (GradedAlgHom.id ℚ B) (generator 1 ᵍ⊗ₜ[ℚ] payload) = _
  rw [map_tmul]
  change ExteriorAlgebra.map erase (ExteriorAlgebra.ι ℚ (Pi.single 1 1)) ᵍ⊗ₜ[ℚ] payload = _
  rw [ExteriorAlgebra.map_apply_ι]
  have keep : erase (Pi.single 1 1) = Pi.single 1 1 := by simp [erase]
  rw [keep]

private def coord (i : Fin 2) (q : (ℚ × ℚ) →ₗ[ℚ] ℚ) : T →ₗ[ℚ] ℚ :=
  LinearMap.proj i ∘ₗ ExteriorAlgebra.ιInv (R := ℚ) ∘ₗ
    (TensorProduct.rid ℚ E).toLinearMap ∘ₗ TensorProduct.map LinearMap.id q ∘ₗ
      (of ℚ A B).symm.toLinearMap

private theorem read (i j : Fin 2) (q : (ℚ × ℚ) →ₗ[ℚ] ℚ) :
    coord i q (generator j ᵍ⊗ₜ[ℚ] payload) = q payload * (Pi.single j (1 : ℚ) : V) i := by
  change ExteriorAlgebra.ιInv (R := ℚ) (TensorProduct.rid ℚ E
    (TensorProduct.map LinearMap.id q (generator j ⊗ₜ[ℚ] payload))) i = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul,
    ExteriorAlgebra.ι_leftInverse]
  rfl

-- Both exterior supports are visible, and each carries both unchanged scalar coordinates.
example : (coord 0 (LinearMap.fst ℚ ℚ ℚ) (lost + retained),
    coord 0 (LinearMap.snd ℚ ℚ ℚ) (lost + retained),
    coord 1 (LinearMap.fst ℚ ℚ ℚ) (lost + retained),
    coord 1 (LinearMap.snd ℚ ℚ ℚ) (lost + retained)) = (2, 3, 2, 3) := by
  simp [map_add, read, payload]

example : (coord 0 (LinearMap.fst ℚ ℚ ℚ) (transported (lost + retained)),
    coord 0 (LinearMap.snd ℚ ℚ ℚ) (transported (lost + retained)),
    coord 1 (LinearMap.fst ℚ ℚ ℚ) (transported (lost + retained)),
    coord 1 (LinearMap.snd ℚ ℚ ℚ) (transported (lost + retained))) = (0, 0, 2, 3) := by
  rw [map_add, lostImage, retainedImage, zero_add]
  simp [read, payload]

example : ¬ Function.Injective transported := by
  intro injective
  have h : lost = 0 := injective (lostImage.trans (map_zero transported).symm)
  have coordinate := congrArg (coord 0 (LinearMap.fst ℚ ℚ ℚ)) h
  norm_num [read, payload] at coordinate

end MathlibExtTest.GradedTensorSupportLoss
