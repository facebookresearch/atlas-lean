/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryImage
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveSubcomplexComparison

/-!
# The surviving actual primitive boundary class

The native primitive kernel kills the original x-functional. This proves
that its degree-zero differential has zero e-coordinate and constructs an
actual chain-map detector to the degree-one single complex. The original
e-cycle lifts to the primitive kernel and splits this detector. Its native
homology class is therefore nonzero, while the actual kernel comparison
kills it because e bounds only in the original differential disk.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "CC" => CochainComplex MC ℤ
local notation "U" => unitComplex
local notation "K" => object

/-- The actual retained primitive subcomplex, using the native complex kernel. -/
abbrev primitives : CC := ComonObj.primitives K g

/-- The actual original primitive inclusion. -/
def primitiveι : primitives ⟶ K := kernel.ι (ComonObj.primitiveEquation K g)

/-- Split tensor detection proves that the primitive kernel kills the actual quotient. -/
theorem primitiveι_quotient : primitiveι ≫ equationQuotient = 0 := by
  apply (cancel_mono equationImage).mp
  rw [zero_comp, Category.assoc, ← primitiveEquation_factor]
  exact kernel.condition _

/-- In particular, the original x-functional vanishes on the actual primitive subcomplex. -/
theorem primitiveι_word : primitiveι ≫ wordFunctional = 0 := by
  have h := congrArg (fun f : primitives ⟶ U ⊞ U => f ≫ biprod.snd) primitiveι_quotient
  simpa only [Category.assoc, equationQuotient, biprod.lift_snd, zero_comp] using h

/-- The original e-cycle satisfies the actual primitive equation. -/
theorem e_primitive : e ≫ ComonObj.primitiveEquation K g = 0 := by
  have h : e ≫ equationQuotient = 0 := by
    apply biprod.hom_ext <;> simp [equationQuotient, Preadditive.comp_neg]
  rw [primitiveEquation_factor, ← Category.assoc, h, zero_comp]

/-- Native kernel descent of the actual e-cycle. -/
def eToPrimitives : degreeOne ⟶ primitives := kernel.lift _ e e_primitive

@[reassoc (attr := simp)]
theorem eToPrimitives_ι : eToPrimitives ≫ primitiveι = e := kernel.lift_ι _ _ _

private def detectorComponent : primitives.X 1 ⟶ 𝟙_ MC :=
  primitiveι.f 1 ≫ (biprod.snd : K ⟶ disk).f 1 ≫ diskOneIso.hom

private theorem detector_d01 : primitives.d 0 1 ≫ detectorComponent = 0 := by
  have hword : (primitiveι ≫ (biprod.snd : K ⟶ disk)).f 0 ≫ diskZeroIso.hom = 0 := by
    have h := congrArg (fun f : primitives ⟶ U => f.f 0 ≫ unitZeroIso.hom) primitiveι_word
    simpa only [HomologicalComplex.comp_f, wordFunctional, diskFunctional,
      HomologicalComplex.mkHomToSingle_f, Category.assoc, unitZeroIso,
      Iso.inv_hom_id_assoc, HomologicalComplex.zero_f, zero_comp] using h
  have hd : disk.d 0 1 ≫ diskOneIso.hom = diskZeroIso.hom := by
    apply (cancel_epi diskZeroIso.inv).mp
    simpa only [Category.assoc, Iso.inv_hom_id] using disk_d01
  have hc := (primitiveι ≫ (biprod.snd : K ⟶ disk)).comm 0 1
  change primitives.d 0 1 ≫ (primitiveι ≫ (biprod.snd : K ⟶ disk)).f 1 ≫ diskOneIso.hom = 0
  rw [← Category.assoc, ← hc, Category.assoc, hd]
  exact hword

/-- The actual primitive kernel has a chain-map detector to the degree-one single complex. -/
def primitiveDetector : primitives ⟶ degreeOne :=
  HomologicalComplex.mkHomToSingle detectorComponent (by
    intro i hi
    have h : i = 0 := by simp only [ComplexShape.up_Rel] at hi; omega
    subst i
    exact detector_d01)

/-- The original e-cycle actually splits the degree-one detector. -/
theorem eToPrimitives_detector : eToPrimitives ≫ primitiveDetector = 𝟙 degreeOne := by
  ext n
  by_cases hn : n = 1
  · subst n
    have he := congrArg (fun f : degreeOne ⟶ K => f.f 1) eToPrimitives_ι
    have hp : (biprod.inr : disk ⟶ K).f 1 ≫ (biprod.snd : K ⟶ disk).f 1 = 𝟙 (disk.X 1) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
        using congrArg (fun f : disk ⟶ disk => f.f 1) (biprod.inr_snd (X := vertices) (Y := disk))
    simp only [HomologicalComplex.comp_f, primitiveDetector, HomologicalComplex.mkHomToSingle_f]
    change eToPrimitives.f 1 ≫ primitiveι.f 1 ≫ (biprod.snd : K ⟶ disk).f 1 ≫
      diskOneIso.hom ≫ (singleObjXSelf (ComplexShape.up ℤ) 1 (𝟙_ MC)).inv = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, he]
    simp only [e, HomologicalComplex.comp_f, diskCycle, HomologicalComplex.mkHomFromSingle_f,
      Category.assoc]
    slice_lhs 3 4 => rw [hp]
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 1 (𝟙_ MC) n hn).eq_of_src _ _

/-- The native degree-one single homology class with actual coordinate one. -/
def singleClass : degreeOne.homology 1 :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).inv (1 : ℤ)

theorem singleClass_ne_zero : singleClass ≠ 0 := by
  intro h
  have q := congrArg (fun x : degreeOne.homology 1 =>
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom x) h
  have hc := congrArg (fun f : 𝟙_ MC ⟶ 𝟙_ MC => f (1 : ℤ))
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).inv_hom_id
  change (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom singleClass = 1 at hc
  rw [hc] at q
  simp only [map_zero] at q
  norm_num at q

/-- The original nonzero e-class in the actual primitive-subcomplex homology. -/
def primitiveClass : primitives.homology 1 := homologyMap eToPrimitives 1 singleClass

/-- The actual chain-map detector retains the original degree-one homology coordinate. -/
theorem primitiveClass_detector : homologyMap primitiveDetector 1 primitiveClass = singleClass := by
  have h : homologyMap eToPrimitives 1 ≫ homologyMap primitiveDetector 1 = 𝟙 (degreeOne.homology 1) := by
    rw [← homologyMap_comp, eToPrimitives_detector, homologyMap_id]
  exact congrArg (fun f : degreeOne.homology 1 ⟶ degreeOne.homology 1 => f singleClass) h

/-- The e-class is nonzero in the actual primitive-subcomplex homology. -/
theorem primitiveClass_ne_zero : primitiveClass ≠ 0 := by
  intro h
  apply singleClass_ne_zero
  rw [← primitiveClass_detector, h, map_zero]

/-- The actual primitive class dies in the original complex homology. -/
theorem primitiveClass_original_zero : homologyMap primitiveι 1 primitiveClass = 0 := by
  have h : eToPrimitives ≫ primitiveι = diskCycle ≫ (biprod.inr : disk ⟶ K) := eToPrimitives_ι
  have hh : homologyMap eToPrimitives 1 ≫ homologyMap primitiveι 1 = 0 := by
    rw [← homologyMap_comp, h, homologyMap_comp, diskCycle_homology_zero, zero_comp]
  exact congrArg (fun f : degreeOne.homology 1 ⟶ K.homology 1 => f singleClass) hh

/-- The genuine H(ker δ) to ker(Hδ) comparison kills this genuine nonzero primitive class. -/
theorem primitiveClass_comparison_zero :
    homologyKernelComparison (ComonObj.primitiveEquation K g) 1 primitiveClass = 0 := by
  have hi : Function.Injective (kernel.ι (homologyMap (ComonObj.primitiveEquation K g) 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  rw [map_zero]
  have h := congrArg (fun f : primitives.homology 1 ⟶ K.homology 1 => f primitiveClass)
    (homologyKernelComparison_ι (ComonObj.primitiveEquation K g) 1)
  simpa only [primitiveι, primitiveClass_original_zero] using h

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
