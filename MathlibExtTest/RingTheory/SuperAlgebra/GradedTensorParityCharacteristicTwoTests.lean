/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociatorNaturality
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis

/-! In characteristic two, the total projections still detect grading when signs coincide. -/

noncomputable section

open scoped TensorProduct
open GradedTensorProduct

namespace GradedTensorParityCharacteristicTwoTests

private abbrev k := ZMod 2
private abbrev V := Fin 2 → k
private abbrev E := ExteriorAlgebra k V
private abbrev Q : QuadraticForm k V := 0
private abbrev A := CliffordAlgebra.evenOdd Q
private abbrev B := GradedAlgebra.trivialGrading k k
private abbrev tensor := A ᵍ⊗[k] B
private abbrev generator (i : Fin 2) : E := ExteriorAlgebra.ι k (Pi.single i 1)

private def exchange : V →ₗ[k] V where
  toFun v i := if i = 0 then v 1 else v 0
  map_add' v w := by ext i; by_cases h : i = 0 <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i = 0 <;> simp [h]

private abbrev exchangeE := ExteriorAlgebra.map exchange

private theorem generatorRange :
    (LinearMap.range (CliffordAlgebra.ι Q)).map exchangeE.toLinearMap ≤
      LinearMap.range (CliffordAlgebra.ι Q) := by
  rintro _ ⟨z, ⟨v, hv⟩, rfl⟩
  refine ⟨exchange v, ?_⟩
  rw [← hv]
  exact (ExteriorAlgebra.map_apply_ι exchange v).symm

private def move : A →ₐᵍ[k] A where
  toAlgHom := exchangeE
  map_mem := by
    intro i x hx
    have preserve : (A i).map exchangeE.toLinearMap ≤ A i := by
      simp only [A, CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
      refine iSup_le fun n ↦ ?_
      exact (pow_le_pow_left' generatorRange _).trans (le_iSup
        (fun j : {m : ℕ // (m : ZMod 2) = i} ↦ LinearMap.range (CliffordAlgebra.ι Q) ^ j.val) n)
    exact preserve ⟨x, hx, rfl⟩

private abbrev moved : tensor := parityMap move (GradedAlgHom.id k B)
  (generator 0 ᵍ⊗ₜ[k] (1 : k))
private abbrev expected : tensor := generator 1 ᵍ⊗ₜ[k] (1 : k)

private theorem moved_value : moved = expected := by
  change map move (GradedAlgHom.id k B) (generator 0 ᵍ⊗ₜ[k] (1 : k)) = _
  rw [map_tmul]
  change ExteriorAlgebra.map exchange (ExteriorAlgebra.ι k (Pi.single 0 1)) ᵍ⊗ₜ[k] (1 : k) = _
  rw [ExteriorAlgebra.map_apply_ι]
  have read : exchange (Pi.single 0 1) = Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [exchange]
  rw [read]

private theorem factorProjection {D : Type*} [Ring D] [Algebra k D]
    (G : ZMod 2 → Submodule k D) [GradedAlgebra G] {d : ZMod 2} {x : D}
    (hx : x ∈ G d) (i : ZMod 2) : GradedAlgebra.proj G i x = if i = d then x else 0 := by
  by_cases same : i = d
  · subst i
    simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same G hx
  · simpa [GradedAlgebra.proj_apply, same] using DirectSum.decompose_of_mem_ne G hx (Ne.symm same)

private theorem oddProjection : GradedAlgebra.proj (grading A B) 1 moved = expected := by
  have oddMem : generator 1 ∈ A 1 := CliffordAlgebra.ι_mem_evenOdd_one Q _
  have evenMem : (1 : k) ∈ B 0 := by simp [B, GradedAlgebra.trivialGrading]
  rw [moved_value, proj_grading]
  simp [parityProjection, parityComponent_tmul, factorProjection A oddMem,
    factorProjection B evenMem]

private theorem evenProjection : GradedAlgebra.proj (grading A B) 0 moved = 0 := by
  have oddMem : generator 1 ∈ A 1 := CliffordAlgebra.ι_mem_evenOdd_one Q _
  have evenMem : (1 : k) ∈ B 0 := by simp [B, GradedAlgebra.trivialGrading]
  rw [moved_value, proj_grading]
  simp [parityProjection, parityComponent_tmul, factorProjection A oddMem,
    factorProjection B evenMem, GradedTensorProduct.tmul]

private def coordinate (i : Fin 2) : tensor →ₗ[k] k :=
  LinearMap.proj i ∘ₗ ExteriorAlgebra.ιInv (R := k) ∘ₗ
    (TensorProduct.rid k E).toLinearMap ∘ₗ (of k A B).symm.toLinearMap

example : coordinate 1 (GradedAlgebra.proj (grading A B) 1 moved) = 1 ∧
    coordinate 0 (GradedAlgebra.proj (grading A B) 1 moved) = 0 ∧
    coordinate 1 (GradedAlgebra.proj (grading A B) 0 moved) = 0 := by
  rw [oddProjection, evenProjection, map_zero]
  have read (i : Fin 2) : coordinate i expected = (Pi.single (1 : Fin 2) (1 : k) : V) i := by
    change ExteriorAlgebra.ιInv (R := k) (TensorProduct.rid k E
      (generator 1 ⊗ₜ[k] (1 : k))) i = _
    rw [TensorProduct.rid_tmul, one_smul, ExteriorAlgebra.ι_leftInverse]
  simp [read]

example : parity A B moved = moved ∧ parity A B moved = -moved := by
  have hneg : -moved = moved := by
    rw [← neg_one_smul k moved, show (-1 : k) = 1 from rfl, one_smul]
  have parityRead : parity A B moved = -moved := by
    rw [parity_eq_gradeInvolution, GradedAlgebra.gradeInvolution_apply,
      evenProjection, oddProjection, moved_value]
    simp
  exact ⟨parityRead.trans hneg, parityRead⟩

end GradedTensorParityCharacteristicTwoTests
