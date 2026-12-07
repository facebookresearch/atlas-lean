/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Cohomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# DG pairings of single cochain objects

An original morphism `A ⊗ B ⟶ T` gives a DG pairing of the native
single complexes in degrees `n,m,n+m`. All their differentials are
zero, so the original cochain Leibniz equation holds with its integral
Koszul sign. The component, cycle and cohomology readouts recover the
given morphism under the canonical single-complex comparisons.

Original coefficient squares also give DG compatibility of these
pairings. No cohomology product or page product is given as input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace HomologicalComplex.DGCochainPairing

section Pairings

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- An original tensor morphism gives a DG pairing of three native single cochain complexes. -/
def singlePairing (A B T : C) (n m : ℤ) (p : A ⊗ B ⟶ T) :
    Degreewise ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A)
      ((HomologicalComplex.single C (ComplexShape.up ℤ) m).obj B)
      ((HomologicalComplex.single C (ComplexShape.up ℤ) (n + m)).obj T) where
  pair i j := if h : i = n ∧ j = m then
    ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) n A i h.1).hom ⊗ₘ
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) m B j h.2).hom) ≫ p ≫
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (n + m) T (i + j)
        (by rw [h.1, h.2])).inv
    else 0
  leibniz i j := by
    simp only [HomologicalComplex.single_obj_d, comp_zero,
      MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
      zero_comp, smul_zero, add_zero]

/-- The component product reads out the original morphism in the native single-object chart. -/
@[reassoc]
theorem singlePairing_component (A B T : C) (n m : ℤ) (p : A ⊗ B ⟶ T) :
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n A).inv ⊗ₘ
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m B).inv) ≫
      (singlePairing A B T n m p).pairAt n m (n + m) rfl ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (n + m) T).hom = p := by
  rw [Degreewise.pairAt_sum]
  dsimp only [singlePairing]
  rw [dif_pos (show n = n ∧ m = m from ⟨rfl, rfl⟩)]
  simp [Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- Original coefficient compatibility gives DG compatibility of the native single pairings. -/
theorem singlePairing_compatible {A B T A' B' T' : C} (n m : ℤ)
    (p : A ⊗ B ⟶ T) (p' : A' ⊗ B' ⟶ T')
    (f : A ⟶ A') (g : B ⟶ B') (h : T ⟶ T')
    (w : (f ⊗ₘ g) ≫ p' = p ≫ h) :
    (singlePairing A B T n m p).Compatible (singlePairing A' B' T' n m p')
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map f)
      ((HomologicalComplex.single C (ComplexShape.up ℤ) m).map g)
      ((HomologicalComplex.single C (ComplexShape.up ℤ) (n + m)).map h) := by
  intro i j
  by_cases hi : i = n
  · by_cases hj : j = m
    · subst i j
      simp only [singlePairing, dif_pos (show n = n ∧ m = m from ⟨rfl, rfl⟩),
        HomologicalComplex.single_map_f_self, ← tensorHom_comp_tensorHom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      rw [← Category.assoc (f ⊗ₘ g), w, Category.assoc]
    · simp only [singlePairing, dif_neg (fun h : i = n ∧ j = m => hj h.2), comp_zero, zero_comp]
  · simp only [singlePairing, dif_neg (fun h : i = n ∧ j = m => hi h.1), comp_zero, zero_comp]

end Pairings

section Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- The native cycle product of the single pairing reads out the original tensor morphism. -/
@[reassoc]
theorem singlePairing_cycles (A B T : C) (n m : ℤ) (p : A ⊗ B ⟶ T) :
    ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n A).inv ⊗ₘ
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) m B).inv) ≫
      (singlePairing A B T n m p).cycleProductAt n m (n + m) rfl ≫
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) (n + m) T).hom = p := by
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom, Degreewise.cycleProductAt_i_assoc,
    tensorHom_comp_tensorHom_assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  exact singlePairing_component A B T n m p

variable [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]

/-- The native cohomology product of the single pairing reads out the original tensor morphism. -/
@[reassoc]
theorem singlePairing_cohomology (A B T : C) (n m : ℤ) (p : A ⊗ B ⟶ T) :
    ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n A).inv ⊗ₘ
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) m B).inv) ≫
      (singlePairing A B T n m p).homologyProductAt n m (n + m) rfl ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (n + m) T).hom = p := by
  rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    ← tensorHom_comp_tensorHom_assoc, Degreewise.homologyProductAt_π_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact singlePairing_cycles A B T n m p

end Cohomology
end HomologicalComplex.DGCochainPairing
