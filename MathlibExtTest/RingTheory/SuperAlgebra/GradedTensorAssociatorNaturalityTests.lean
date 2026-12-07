/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociatorNaturality
import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator
import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociatorNaturality
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A map of an exterior factor moves its odd generator to a different coordinate, and
interchanging the scalar coordinates of a separate even factor changes the read coefficient. -/

noncomputable section

open scoped TensorProduct

namespace GradedTensorAssociatorNaturalityTests

open GradedTensorProduct

private abbrev V := Fin 2 → ℚ
private abbrev E := ExteriorAlgebra ℚ V
private abbrev Q : QuadraticForm ℚ V := 0
private abbrev A := CliffordAlgebra.evenOdd Q
private abbrev C := GradedAlgebra.trivialGrading ℚ (ℚ × ℚ)
private abbrev basis := Pi.basisFun ℚ (Fin 2)
private abbrev eb := basis.ExteriorAlgebra
private abbrev odd (i : Fin 2) : E := ExteriorAlgebra.ι ℚ (basis i)

private theorem oddBasis (i : Fin 2) : odd i = eb {i} := by
  symm
  have hcard : ({i} : Finset (Fin 2)).card = 1 := Finset.card_singleton i
  have hi : ({i} : Finset (Fin 2)).orderEmbOfFin hcard 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} hcard 0)
  rw [ExteriorAlgebra.basis_apply_ofCard basis hcard]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, hi]

private def moveVector : V →ₗ[ℚ] V where
  toFun v i := if i = 0 then v 1 else v 0
  map_add' v w := by ext i; by_cases h : i = 0 <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i = 0 <;> simp [h]

private abbrev φ : E →ₐ[ℚ] E := ExteriorAlgebra.map moveVector

private theorem imageLe : (LinearMap.range (CliffordAlgebra.ι Q)).map φ.toLinearMap ≤
    LinearMap.range (CliffordAlgebra.ι Q) := by
  rintro _ ⟨z, ⟨v, hv⟩, rfl⟩
  refine ⟨moveVector v, ?_⟩
  rw [← hv]
  exact (ExteriorAlgebra.map_apply_ι moveVector v).symm

private def moveOdd : A →ₐᵍ[ℚ] A where
  toAlgHom := φ
  map_mem := by
    intro i a ha
    have hl : (A i).map φ.toLinearMap ≤ A i := by
      simp only [A, CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
      refine iSup_le fun n ↦ ?_
      exact (pow_le_pow_left' imageLe _).trans (le_iSup (fun j : {m : ℕ // (m : ZMod 2) = i} ↦
        LinearMap.range (CliffordAlgebra.ι Q) ^ j.val) n)
    exact hl ⟨a, ha, rfl⟩

private theorem readOdd : moveOdd (odd 0) = odd 1 := by
  change ExteriorAlgebra.map moveVector (ExteriorAlgebra.ι ℚ (basis 0)) = _
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext i
  fin_cases i <;> simp [moveVector, basis]

private def swapScalar : C →ₐᵍ[ℚ] C where
  toAlgHom :=
    { toFun := Prod.swap
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  map_mem := by
    intro i x hx
    by_cases hi : i = 0
    · simp [C, GradedAlgebra.trivialGrading, hi]
    · have hz : x = 0 := by simpa [C, GradedAlgebra.trivialGrading, hi] using hx
      subst x
      exact Submodule.zero_mem _

private abbrev gId := GradedAlgHom.id ℚ A
private abbrev even : ℚ × ℚ := (0, 3)
private abbrev AB := grading A A
private abbrev AC := grading A C
private theorem hA : GradedAlgebra.IsSupercommutative A :=
  ExteriorAlgebra.evenOdd_isSupercommutative
private theorem hC : GradedAlgebra.IsSupercommutative C := by
  intro i j a b ha hb
  exact GradedAlgebra.trivialGrading_sign ha hb

private abbrev assoc := parityAssoc A A C hA hA hC
private abbrev leftMap := map (parityMap moveOdd gId) swapScalar
private abbrev rightMap := map moveOdd (parityMap gId swapScalar)
private abbrev input : AB ᵍ⊗[ℚ] C := (odd 0 ᵍ⊗ₜ[ℚ] odd 0) ᵍ⊗ₜ[ℚ] even

private theorem readAssoc (a b : E) (c : ℚ × ℚ) :
    assoc ((a ᵍ⊗ₜ[ℚ] b) ᵍ⊗ₜ[ℚ] c) = a ᵍ⊗ₜ[ℚ] (b ᵍ⊗ₜ[ℚ] c) := by
  change parityAssocHom A A C hA hA hC ((a ᵍ⊗ₜ[ℚ] b) ᵍ⊗ₜ[ℚ] c) = _
  unfold parityAssocHom
  rw [parityLift_tmul, parityLift_tmul]
  change ((a ᵍ⊗ₜ[ℚ] (1 : A ᵍ⊗[ℚ] C)) * includeRight A AC (b ᵍ⊗ₜ[ℚ] (1 : ℚ × ℚ))) *
    includeRight A AC ((1 : E) ᵍ⊗ₜ[ℚ] c) = _
  rw [mul_assoc, ← map_mul, tmul_one_mul_one_tmul]
  exact tmul_one_mul_one_tmul A AC a (b ᵍ⊗ₜ[ℚ] c)

private theorem readLeftPath : assoc (leftMap input) =
    odd 1 ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] ((3, 0) : ℚ × ℚ)) := by
  change assoc (map (parityMap moveOdd gId) swapScalar ((odd 0 ᵍ⊗ₜ[ℚ] odd 0) ᵍ⊗ₜ[ℚ] even)) = _
  rw [map_tmul]
  change assoc ((map moveOdd gId (odd 0 ᵍ⊗ₜ[ℚ] odd 0)) ᵍ⊗ₜ[ℚ] ((3, 0) : ℚ × ℚ)) = _
  rw [map_tmul, readOdd, readAssoc]
  rfl

private theorem readRightPath : rightMap (assoc input) =
    odd 1 ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] ((3, 0) : ℚ × ℚ)) := by
  rw [show assoc input = odd 0 ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] even) from readAssoc _ _ _]
  rw [map_tmul, readOdd]
  change odd 1 ᵍ⊗ₜ[ℚ] (map gId swapScalar (odd 0 ᵍ⊗ₜ[ℚ] even)) = _
  rw [map_tmul]
  rfl

private def coeff : (E ⊗[ℚ] E) →ₗ[ℚ] ℚ := (eb.tensorProduct eb).coord ({1}, {0})
private def read : (A ᵍ⊗[ℚ] AC) →ₗ[ℚ] ℚ :=
  coeff ∘ₗ TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ E).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
      (LinearMap.fst ℚ ℚ ℚ) ∘ₗ (of ℚ A C).symm.toLinearMap) ∘ₗ (of ℚ A AC).symm.toLinearMap

private theorem readPure (i : Fin 2) (c : ℚ × ℚ) :
    read (odd i ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] c)) = if i = 1 then c.1 else 0 := by
  change coeff (TensorProduct.map LinearMap.id
    ((TensorProduct.rid ℚ E).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
      (LinearMap.fst ℚ ℚ ℚ) ∘ₗ (of ℚ A C).symm.toLinearMap)
        (odd i ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] c))) = _
  rw [TensorProduct.map_tmul]
  change coeff (odd i ⊗ₜ[ℚ] (TensorProduct.rid ℚ E
    (TensorProduct.map LinearMap.id (LinearMap.fst ℚ ℚ ℚ) (odd 0 ⊗ₜ[ℚ] c)))) = _
  rw [TensorProduct.map_tmul]
  change coeff (odd i ⊗ₜ[ℚ] (TensorProduct.rid ℚ E (odd 0 ⊗ₜ[ℚ] c.1))) = _
  rw [TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul, oddBasis, oddBasis]
  fin_cases i <;> simp [coeff]

example : read (assoc (leftMap input)) = 3 := by rw [readLeftPath, readPure]; rfl
example : read (rightMap (assoc input)) = 3 := by rw [readRightPath, readPure]; rfl
example : read (assoc (map (parityMap gId gId) swapScalar input)) = 0 := by
  change read (assoc (map (parityMap gId gId) swapScalar
    ((odd 0 ᵍ⊗ₜ[ℚ] odd 0) ᵍ⊗ₜ[ℚ] even))) = 0
  rw [map_tmul]
  change read (assoc ((map gId gId (odd 0 ᵍ⊗ₜ[ℚ] odd 0)) ᵍ⊗ₜ[ℚ] ((3, 0) : ℚ × ℚ))) = 0
  rw [map_tmul]
  change read (assoc ((odd 0 ᵍ⊗ₜ[ℚ] odd 0) ᵍ⊗ₜ[ℚ] ((3, 0) : ℚ × ℚ))) = 0
  rw [readAssoc, readPure]
  rfl

example : read (map moveOdd (parityMap gId (GradedAlgHom.id ℚ C)) (assoc input)) = 0 := by
  rw [show assoc input = odd 0 ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] even) from readAssoc _ _ _]
  rw [map_tmul, readOdd]
  change read (odd 1 ᵍ⊗ₜ[ℚ] (map gId (GradedAlgHom.id ℚ C) (odd 0 ᵍ⊗ₜ[ℚ] even))) = 0
  rw [map_tmul]
  change read (odd 1 ᵍ⊗ₜ[ℚ] (odd 0 ᵍ⊗ₜ[ℚ] even)) = 0
  rw [readPure]
  rfl

example : assoc.toAlgHom.comp leftMap = rightMap.comp assoc.toAlgHom :=
  parityAssoc_naturality moveOdd gId swapScalar hA hA hC hA hA hC

end GradedTensorAssociatorNaturalityTests
