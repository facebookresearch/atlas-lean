/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceMapComposition
public import MathlibExtTest.Algebra.Category.ModuleCat.NoninjectiveExactSourceReaderTests

/-!
# Two actual restrictions on the original field-module reader

Restriction from ZMod 3 modules through ZMod 9 modules and then to integer
modules is canonically identified with the original integer restriction.
The native single complex retains its original nonzero coefficient. Its
specified reader has the same successive and composite source comparisons,
including a scalar-three coefficient on the intermediate source category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RestrictionTowerOriginalReader

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open ThreeTargetsNonflatPresentation NoninvertibleSourceCoefficientReader
open NoninjectiveExactSourceReader
open CategoryTheory.Functor.RightDerived

abbrev C₉ := ModuleCat.{0} (ZMod 9)

/-- The first actual restriction is along the quotient ring map ZMod 9 → ZMod 3. -/
abbrev S₉₃ : C₃ ⥤ C₉ :=
  ModuleCat.restrictScalars (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))

/-- The second actual restriction forgets the ZMod 9 scalar structure to integers. -/
abbrev Sℤ₉ : C₉ ⥤ C := ModuleCat.restrictScalars (algebraMap ℤ (ZMod 9))

/-- The native restriction-composition Iso retains the original integer source functor. -/
def totalRestrictionIso : S₉₃ ⋙ Sℤ₉ ≅ NoninjectiveExactSourceReader.S :=
  (ModuleCat.restrictScalarsComp' (algebraMap ℤ (ZMod 9))
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (algebraMap ℤ (ZMod 3)) (by
      ext z
      simp)).symm

/-- The two actual source coefficients are the original Hom functor after restriction. -/
abbrev Q₉ : C₉ ⥤ AddCommGrpCat.{0} := Sℤ₉ ⋙ T
abbrev P₃ : C₃ ⥤ AddCommGrpCat.{0} := S₉₃ ⋙ Q₉

/-- The intermediate coefficient is the original scalar-three transformation. -/
abbrev middleThree : Q₉ ⟶ Sℤ₉ ⋙ T := Functor.whiskerLeft Sℤ₉ sourceThree

/-- Direct and successive comparison maps agree for these two actual source functors. -/
theorem tower_comparison (n : ℕ) :
    rightDerivedExactSourceMap S₉₃ P₃ Q₉ (𝟙 P₃) n ≫
        Functor.whiskerLeft S₉₃ (rightDerivedExactSourceMap Sℤ₉ Q₉ T middleThree n) ≫
        (Functor.associator S₉₃ Sℤ₉ (T.rightDerived n)).inv =
      rightDerivedExactSourceMap (S₉₃ ⋙ Sℤ₉) P₃ T
        (Functor.whiskerLeft S₉₃ middleThree ≫
          (Functor.associator S₉₃ Sℤ₉ T).inv) n := by
  simpa only [Category.id_comp] using
    rightDerivedExactSourceMap_comp S₉₃ Sℤ₉ P₃ Q₉ T (𝟙 P₃) middleThree n

/-- The original single-complex model is reused without another model constructor. -/
abbrev model := NoninjectiveExactSourceReader.K

/-- The coefficient object identifies with the same original integer three-torsion module. -/
def originalObjectIso : (S₉₃ ⋙ Sℤ₉).obj Y ≅ torsion :=
  totalRestrictionIso.app Y ≪≫ restrictedYIsoTorsion

/-- The original coefficient is defined before its homology or derived readout. -/
abbrev coefficient : P₃.obj Y := originalObjectIso.inv

/-- Native single-complex homology supplies the original coefficient reader. -/
def homologyReaderIso : ((P₃.mapHomologicalComplex (.up ℕ)).obj model).homology 2 ≅ P₃.obj Y :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.up ℕ) 2).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex P₃ (.up ℕ) 2).app Y) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℕ) 2 (P₃.obj Y)

/-- The same nonzero coefficient gives the original cochain class. -/
def originalClass : ((P₃.mapHomologicalComplex (.up ℕ)).obj model).homology 2 :=
  homologyReaderIso.inv coefficient

/-- The specified degree-zero reader retains the original native unit. -/
def reader : ((P₃.mapHomologicalComplex (.up ℕ)).obj model).homology 2 ⟶
    (P₃.rightDerived 0).obj Y := homologyReaderIso.hom ≫ P₃.toRightDerivedZero.app Y

/-- The original coefficient is nonzero on the original three-torsion module. -/
theorem coefficient_ne_zero : coefficient ≠ 0 := by
  intro h
  have hi := originalObjectIso.inv_hom_id
  change coefficient ≫ originalObjectIso.hom = 𝟙 torsion at hi
  rw [h, zero_comp] at hi
  have hx := congrArg (fun f : torsion ⟶ torsion => f (1 : ZMod 3)) hi
  change (0 : ZMod 3) = 1 at hx
  exact (by decide : (1 : ZMod 3) ≠ 0) hx.symm

/-- The original cochain class reads as that same coefficient. -/
theorem originalClass_read : homologyReaderIso.hom originalClass = coefficient :=
  congrArg (fun f : P₃.obj Y ⟶ P₃.obj Y => f coefficient) homologyReaderIso.inv_hom_id

/-- The original class is nonzero before either source comparison. -/
theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact coefficient_ne_zero (by simpa only [h, map_zero] using originalClass_read.symm)

/-- The native degree-zero reader does not annihilate the original class. -/
theorem reader_class_ne_zero : reader originalClass ≠ 0 := by
  intro h
  have hc : reader ≫ P₃.rightDerivedZeroIsoSelf.hom.app Y = homologyReaderIso.hom := by
    change (homologyReaderIso.hom ≫ P₃.rightDerivedZeroIsoSelf.inv.app Y) ≫
      P₃.rightDerivedZeroIsoSelf.hom.app Y = homologyReaderIso.hom
    simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]
  have hx := congrArg (fun f => f originalClass) hc
  change P₃.rightDerivedZeroIsoSelf.hom.app Y (reader originalClass) =
    homologyReaderIso.hom originalClass at hx
  rw [h, map_zero, originalClass_read] at hx
  exact coefficient_ne_zero hx.symm

/-- The original reader has the same two-source and composite comparison paths. -/
theorem tower_reader_composition :
    cochainReaderExactSourceTransport S₉₃ P₃ Q₉ (𝟙 P₃) (.up ℕ) 2 model 0 Y reader ≫
        (rightDerivedExactSourceMap Sℤ₉ Q₉ T middleThree 0).app (S₉₃.obj Y) ≫
        (Functor.associator S₉₃ Sℤ₉ (T.rightDerived 0)).inv.app Y =
      cochainReaderExactSourceTransport (S₉₃ ⋙ Sℤ₉) P₃ T
        (Functor.whiskerLeft S₉₃ middleThree ≫ (Functor.associator S₉₃ Sℤ₉ T).inv)
        (.up ℕ) 2 model 0 Y reader := by
  simpa only [Category.id_comp] using
    cochainReaderExactSourceTransport_comp S₉₃ Sℤ₉ P₃ Q₉ T (𝟙 P₃) middleThree
      (.up ℕ) 2 model 0 Y reader

/-- The intermediate coefficient vanishes on the original object by its original Hom action. -/
theorem middleThree_app_zero : middleThree.app (S₉₃.obj Y) = 0 :=
  congrArg (fun η : T ⟶ T => η.app (Sℤ₉.obj (S₉₃.obj Y))) sourceThree_globally_zero

/-- The combined source coefficient kills the same specified original reader. -/
theorem tower_reader_zero :
    cochainReaderExactSourceTransport (S₉₃ ⋙ Sℤ₉) P₃ T
        (Functor.whiskerLeft S₉₃ middleThree ≫ (Functor.associator S₉₃ Sℤ₉ T).inv)
        (.up ℕ) 2 model 0 Y reader = 0 := by
  have h := cochainReaderExactSourceTransport_unit (S₉₃ ⋙ Sℤ₉) P₃ T
    (Functor.whiskerLeft S₉₃ middleThree ≫ (Functor.associator S₉₃ Sℤ₉ T).inv)
    (.up ℕ) 2 model Y homologyReaderIso.hom
  have hc : (Functor.whiskerLeft S₉₃ middleThree ≫
      (Functor.associator S₉₃ Sℤ₉ T).inv).app Y = 0 := by
    change middleThree.app (S₉₃.obj Y) ≫ 𝟙 _ = 0
    rw [middleThree_app_zero, zero_comp]
  simpa only [reader, hc, zero_comp, comp_zero] using h

end MathlibExtTest.RestrictionTowerOriginalReader
