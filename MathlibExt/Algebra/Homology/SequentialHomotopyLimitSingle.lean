/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitCoefficients
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Native kernel and cokernel cohomology of a degree-zero shifted cone

For an actual morphism f : X→Y, the native complex cone(single(f))[-1]
has H⁰ = Ker(f) and H¹ = Coker(f). The comparisons below are constructed
from the native cone charts, cycle kernel and opcycle cokernel properties.
No comparison isomorphism is supplied as an input. Applying the preserved
single-degree functor to a tower then identifies these with the actual
cohomology of the tower's homotopy limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} (f : X ⟶ Y)

/-- The actual shifted cone of the native degree-zero map. -/
def degreeZeroFiber : CochainComplex C ℤ :=
  (CochainComplex.shiftFunctor C (-1)).obj
    (mappingCone ((single C (ComplexShape.up ℤ) 0).map f))

private abbrev singleMap := (single C (ComplexShape.up ℤ) 0).map f

/-- Its degree zero is the actual source object, using the native cone projection. -/
def degreeZeroFiberZeroIso : (degreeZeroFiber f).X 0 ≅ X where
  hom := (mappingCone.fst (singleMap f)).1.v (-1) 0 (by omega) ≫
    (singleObjXSelf (ComplexShape.up ℤ) 0 X).hom
  inv := (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫
    (mappingCone.inl (singleMap f)).v 0 (-1) (by omega)
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, mappingCone.inl_v_fst_v,
      Category.id_comp, Iso.inv_hom_id]
  hom_inv_id := by
    apply (mappingCone.ext_to_iff (singleMap f) (-1) 0 (by omega) _ _).2
    constructor
    · simp only [Category.assoc, Iso.hom_inv_id_assoc,
        mappingCone.inl_v_fst_v, Category.comp_id, Category.id_comp]
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (-1) (by omega)).eq_of_tgt _ _

/-- Its degree one is the actual target object, using the native right projection. -/
def degreeZeroFiberOneIso : (degreeZeroFiber f).X 1 ≅ Y where
  hom := (mappingCone.snd (singleMap f)).v 0 0 rfl ≫
    (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom
  inv := (singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv ≫ (mappingCone.inr (singleMap f)).f 0
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, mappingCone.inr_f_snd_v,
      Category.id_comp, Iso.inv_hom_id]
  hom_inv_id := by
    apply (mappingCone.ext_to_iff (singleMap f) 0 1 rfl _ _).2
    constructor
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 X 1 (by omega)).eq_of_tgt _ _
    · simp only [Category.assoc, Iso.hom_inv_id_assoc,
        mappingCone.inr_f_snd_v, Category.comp_id, Category.id_comp]

/-- The native shift sign makes the actual differential from zero to one equal to -f. -/
@[reassoc]
theorem degreeZeroFiber_differential :
    (degreeZeroFiberZeroIso f).inv ≫ (degreeZeroFiber f).d 0 1 ≫
        (degreeZeroFiberOneIso f).hom = -f := by
  change _ ≫ (-1 : ℤ).negOnePow •
      (mappingCone (singleMap f)).d (-1) 0 ≫ _ = _
  simp only [Units.smul_def,
    show (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 by decide, neg_one_smul,
    Preadditive.comp_neg, Preadditive.neg_comp]
  rw [degreeZeroFiberZeroIso, degreeZeroFiberOneIso, Category.assoc,
    Category.assoc, mappingCone.d_snd_v (singleMap f) (-1) 0 (by omega),
    single_obj_d, comp_zero, add_zero, ← Category.assoc,
    mappingCone.inl_v_fst_v]
  rw [Category.id_comp, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every other actual shifted-cone degree is zero. -/
theorem isZero_degreeZeroFiber_X (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    IsZero ((degreeZeroFiber f).X n) := by
  change IsZero ((mappingCone (singleMap f)).X (n - 1))
  rw [mappingCone.isZero_X_iff]
  constructor
  · have h : n - 1 + 1 ≠ 0 := by omega
    exact isZero_single_obj_X (ComplexShape.up ℤ) 0 X (n - 1 + 1) h
  · exact isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (n - 1) (by omega)

private def negativeIdentityIso (A : C) : A ≅ A where
  hom := -𝟙 A
  inv := -𝟙 A
  hom_inv_id := by simp
  inv_hom_id := by simp

private theorem degreeZeroFiber_d_square :
    (degreeZeroFiber f).d 0 1 ≫ (degreeZeroFiberOneIso f).hom =
      (degreeZeroFiberZeroIso f).hom ≫ -f := by
  apply (cancel_epi (degreeZeroFiberZeroIso f).inv).1
  rw [← Category.assoc (degreeZeroFiberZeroIso f).inv (degreeZeroFiberZeroIso f).hom (-f),
    Iso.inv_hom_id, Category.id_comp]
  simpa only [Category.assoc] using degreeZeroFiber_differential f

/-- The actual differential kernel identifies with the original morphism kernel. -/
def degreeZeroFiberKernelIso : kernel ((degreeZeroFiber f).d 0 1) ≅ kernel f :=
  kernel.mapIso ((degreeZeroFiber f).d 0 1) (-f)
      (degreeZeroFiberZeroIso f) (degreeZeroFiberOneIso f) (degreeZeroFiber_d_square f) ≪≫
    kernel.mapIso (-f) f (negativeIdentityIso X) (Iso.refl Y) (by simp [negativeIdentityIso])

/-- The actual differential cokernel identifies with the original morphism cokernel. -/
def degreeZeroFiberCokernelIso : cokernel ((degreeZeroFiber f).d 0 1) ≅ cokernel f :=
  cokernel.mapIso ((degreeZeroFiber f).d 0 1) (-f)
      (degreeZeroFiberZeroIso f) (degreeZeroFiberOneIso f) (degreeZeroFiber_d_square f) ≪≫
    cokernel.mapIso (-f) f (negativeIdentityIso X) (Iso.refl Y) (by simp [negativeIdentityIso])

/-- Actual native cycle and kernel properties construct H⁰ of cone(single(f))[-1]. -/
def degreeZeroFiberHomologyZeroIso : (degreeZeroFiber f).homology 0 ≅ kernel f := by
  have hprev : (degreeZeroFiber f).d (-1) 0 = 0 :=
    (isZero_degreeZeroFiber_X f (-1) (by omega) (by omega)).eq_of_src _ _
  let eH := (degreeZeroFiber f).isoHomologyπ (i := -1) (j := 0) ((ComplexShape.up ℤ).prev_eq' (by rfl)) hprev
  let eK := IsLimit.conePointUniqueUpToIso
    ((degreeZeroFiber f).cyclesIsKernel (i := 0) (j := 1) ((ComplexShape.up ℤ).next_eq' (by rfl)))
    (kernelIsKernel ((degreeZeroFiber f).d 0 1))
  exact eH.symm ≪≫ eK ≪≫ degreeZeroFiberKernelIso f

/-- Actual native opcycle and cokernel properties construct H¹ of the same shifted cone. -/
def degreeZeroFiberHomologyOneIso : (degreeZeroFiber f).homology 1 ≅ cokernel f := by
  have hnext : (degreeZeroFiber f).d 1 2 = 0 :=
    (isZero_degreeZeroFiber_X f 2 (by omega) (by omega)).eq_of_tgt _ _
  let eH := (degreeZeroFiber f).isoHomologyι (i := 1) (j := 2) ((ComplexShape.up ℤ).next_eq' (by rfl)) hnext
  let eQ := IsColimit.coconePointUniqueUpToIso
    ((degreeZeroFiber f).opcyclesIsCokernel (i := 0) (j := 1) ((ComplexShape.up ℤ).prev_eq' (by rfl)))
    (cokernelIsCokernel ((degreeZeroFiber f).d 0 1))
  exact eH ≪≫ eQ ≪≫ degreeZeroFiberCokernelIso f

variable [HasCountableProducts C] [HasCountableProducts (CochainComplex C ℤ)]
  (A : ℕᵒᵖ ⥤ C)

/-- The actual degree-zero tower obtained with the native single functor. -/
def degreeZeroTower : ℕᵒᵖ ⥤ CochainComplex C ℤ := A ⋙ single C (ComplexShape.up ℤ) 0

/-- The preserved product of the single-degree tower gives its actual difference arrow iso. -/
def degreeZeroTowerDifferenceIso :
    Arrow.mk ((single C (ComplexShape.up ℤ) 0).map (sequentialDifference A)) ≅
      Arrow.mk (sequentialDifference (degreeZeroTower A)) :=
  Arrow.isoMk
    (PreservesProduct.iso (single C (ComplexShape.up ℤ) 0) (fun n => A.obj (Opposite.op n)))
    (PreservesProduct.iso (single C (ComplexShape.up ℤ) 0) (fun n => A.obj (Opposite.op n))) (by
      simpa only [PreservesProduct.iso_hom, degreeZeroTower] using
        (sequentialDifference_piComparison (single C (ComplexShape.up ℤ) 0) A).symm)

/-- The actual tower holim identifies with the actual degree-zero shifted cone,
using the earned product comparison rather than an input comparison isomorphism. -/
def degreeZeroTowerHomotopyLimitIso :
    degreeZeroFiber (sequentialDifference A) ≅ sequentialHomotopyLimit (degreeZeroTower A) :=
  (CochainComplex.shiftFunctor C (-1)).mapIso
    (homotopyCofiber.mapArrowIso
      ((single C (ComplexShape.up ℤ) 0).map (sequentialDifference A))
      (sequentialDifference (degreeZeroTower A))
      (fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩)
      (degreeZeroTowerDifferenceIso A))

/-- The actual degree-zero tower holim has H⁰ equal to the native difference kernel. -/
def degreeZeroTowerHolimHomologyZeroIso :
    (sequentialHomotopyLimit (degreeZeroTower A)).homology 0 ≅ kernel (sequentialDifference A) :=
  homologyMapIso (degreeZeroTowerHomotopyLimitIso A).symm 0 ≪≫
    degreeZeroFiberHomologyZeroIso (sequentialDifference A)

/-- Its H¹ is the native difference cokernel, the existing concrete sequential lim-one. -/
def degreeZeroTowerHolimHomologyOneIso :
    (sequentialHomotopyLimit (degreeZeroTower A)).homology 1 ≅ sequentialLimOne A :=
  homologyMapIso (degreeZeroTowerHomotopyLimitIso A).symm 1 ≪≫
    degreeZeroFiberHomologyOneIso (sequentialDifference A)

end CochainComplex
