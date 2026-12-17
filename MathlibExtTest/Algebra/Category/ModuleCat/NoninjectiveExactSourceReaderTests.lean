/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceTargetTransport
public import MathlibExtTest.Algebra.Category.ModuleCat.NoninvertibleSourceCoefficientReaderTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Exact restriction without injective preservation and its original reader

Restriction from ZMod 3 modules to integer modules is exact. The regular field
module is injective before restriction, while its integer-module image is the
original noninjective three-torsion module. The canonical source comparison is
a map; in degree one its source is zero and its target is nonzero.

A native single complex retains the same nonzero coefficient in cochain degree
two. Its derived-degree-zero reader satisfies the original unit characteristic
and exact-target interchange. Source connecting maps vanish because every field
module is injective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NoninjectiveExactSourceReader

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open ThreeTargetsNonflatPresentation NoninvertibleSourceCoefficientReader
open CategoryTheory.Functor.RightDerived

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev C₃ := ModuleCat.{0} (ZMod 3)
abbrev Y : C₃ := ModuleCat.of (ZMod 3) (ZMod 3)

/-- The actual exact source functor is native restriction of scalars. -/
abbrev S : C₃ ⥤ C := ModuleCat.restrictScalars (algebraMap ℤ (ZMod 3))

/-- Native vector-space left inverses extend every map across a monomorphism. -/
theorem fieldModule_injective (M : C₃) : Injective M := by
  refine ⟨?_⟩
  intro X Z g f hf
  have hker : LinearMap.ker f.hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective f.hom hker
  refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
  ext x
  change g.hom (l (f.hom x)) = g.hom x
  have hx := DFunLike.congr_fun hl x
  change l (f.hom x) = x at hx
  exact congrArg g.hom hx

/-- The native integer-module equivalence identifies the restricted module with original torsion. -/
def restrictedYIsoTorsion : S.obj Y ≅ torsion :=
  (forget₂ C AddCommGrpCat.{0}).preimageIso (Iso.refl ((forget₂ C AddCommGrpCat.{0}).obj
    torsion))

/-- The original integer presentation obstructs injectivity of the three-torsion module. -/
theorem original_torsion_not_injective : ¬ Injective torsion := by
  intro h
  letI := h
  letI : Mono sequence.f := sequence_shortExact.mono_f
  let e : integers ⟶ torsion := Injective.factorThru sequence.g sequence.f
  have he : sequence.f ≫ e = sequence.g := Injective.comp_factorThru sequence.g sequence.f
  have hz : sequence.f ≫ e = 0 := by
    have ht := congrArg (fun f : torsion ⟶ torsion => e ≫ f) torsion_scalar_three_zero
    change e ≫ ((3 : ℕ) • 𝟙 torsion) = e ≫ 0 at ht
    change ((3 : ℕ) • 𝟙 integers) ≫ e = 0
    simpa only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, comp_zero] using ht
  have hg : sequence.g = 0 := he.symm.trans hz
  have hi := congrArg (fun f : integers ⟶ torsion => f (1 : ℤ)) hg
  change (1 : ZMod 3) = 0 at hi
  exact (by decide : (1 : ZMod 3) ≠ 0) hi

/-- This exact source functor genuinely does not preserve injective objects. -/
theorem S_not_preservesInjectiveObjects : ¬ S.PreservesInjectiveObjects := by
  intro h
  letI := h
  have hi : Injective (S.obj Y) :=
    Functor.PreservesInjectiveObjects.injective_obj (fieldModule_injective Y)
  exact original_torsion_not_injective (Injective.of_iso restrictedYIsoTorsion hi)

/-- The coefficient is the same published Hom(ℤ/3,-), after the actual source change. -/
abbrev P : C₃ ⥤ AddCommGrpCat.{0} := S ⋙ T

/-- The original source scalar-three coefficient is zero on every Hom group. -/
theorem sourceThree_globally_zero : sourceThree = 0 := by
  apply NatTrans.ext
  funext X
  ext f
  change (3 : ℕ) • (f : torsion ⟶ X) = 0
  have h := congrArg (fun q : torsion ⟶ torsion => q ≫ f) torsion_scalar_three_zero
  change ((3 : ℕ) • 𝟙 torsion) ≫ f = 0 ≫ f at h
  simpa only [Preadditive.nsmul_comp, Category.id_comp, zero_comp] using h

/-- The corresponding native derived coefficient is zero in every degree. -/
theorem sourceThree_rightDerived_zero (n : ℕ) (X : C) :
    (NatTrans.rightDerived sourceThree n).app X = 0 := by
  have hC : (NatTrans.mapHomologicalComplex sourceThree (.up ℕ)).app
      (injectiveResolution X).cocomplex = 0 := by
    ext j
    exact congrArg (fun η : T ⟶ T => η.app ((injectiveResolution X).cocomplex.X j))
      sourceThree_globally_zero
  change (HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (.up ℕ) n).map
      ((HomotopyCategory.quotient AddCommGrpCat.{0} (.up ℕ)).map
        ((NatTrans.mapHomologicalComplex sourceThree (.up ℕ)).app
          (injectiveResolution X).cocomplex)) = 0
  rw [hC, Functor.map_zero, Functor.map_zero]

/-- All original derived Hom groups are annihilated by scalar three. -/
theorem derived_three_id_zero (n : ℕ) (X : C) :
    (3 : ℕ) • 𝟙 ((T.rightDerived n).obj X) = 0 := by
  have h := sourceThree_rightDerived_zero n X
  rw [sourceThree_rightDerived] at h
  exact h

/-- Exactness of the original integer presentation makes its derived quotient map monic. -/
theorem original_derived_quotient_mono : Mono ((T.rightDerived 1).map sequence.g) := by
  obtain ⟨w, he⟩ := T.rightDerivedDeltaFunctor.exactMiddle 1 shortExactSequence
  have hf : (T.rightDerived 1).map sequence.f = 0 := by
    change (T.rightDerived 1).map ((3 : ℕ) • 𝟙 integers) = 0
    rw [Functor.map_nsmul, Functor.map_id]
    exact derived_three_id_zero 1 integers
  exact he.mono_g_iff.mpr hf

/-- The original boundary is still nonzero after the original quotient coefficient map. -/
theorem pushed_original_boundary_nonzero :
    T.toRightDerivedZero.app torsion ≫ boundary ≫ (T.rightDerived 1).map sequence.g ≠ 0 := by
  letI := original_derived_quotient_mono
  intro h
  have hw : T.toRightDerivedZero.app torsion ≫ boundary = 0 := by
    apply (cancel_mono ((T.rightDerived 1).map sequence.g)).mp
    simpa only [Category.assoc, zero_comp] using h
  have hi := congrArg (fun f : T.obj torsion ⟶ (T.rightDerived 1).obj integers =>
    f (𝟙 torsion)) hw
  change boundary identityClass = 0 at hi
  exact boundary_identity_ne_zero hi

/-- The target degree-one derived group is nonzero at the restricted source module. -/
theorem target_degreeOne_not_isZero : ¬ IsZero ((T.rightDerived 1).obj (S.obj Y)) := by
  intro h
  have ht := ((T.rightDerived 1).mapIso restrictedYIsoTorsion).isZero_iff.mp h
  exact pushed_original_boundary_nonzero (ht.eq_of_tgt _ _)

/-- Source positive degrees vanish because the original field modules are injective. -/
theorem source_positive_isZero (n : ℕ) (M : C₃) : IsZero ((P.rightDerived (n + 1)).obj M) := by
  letI := fieldModule_injective M
  exact Functor.isZero_rightDerived_obj_injective_succ P n M

/-- The canonical degree-one source comparison cannot be promoted to an isomorphism. -/
theorem source_comparison_degreeOne_not_isIso :
    ¬ IsIso ((rightDerivedExactSourceMap S P T (𝟙 P) 1).app Y) := by
  intro h
  letI := h
  have ht := (asIso ((rightDerivedExactSourceMap S P T (𝟙 P) 1).app Y)).isZero_iff.mp
    (source_positive_isZero 0 Y)
  exact target_degreeOne_not_isZero ht

/-- The cochain model is the native single complex on the same original field module. -/
abbrev K : HomologicalComplex C₃ (.up ℕ) := (HomologicalComplex.single C₃ (.up ℕ) 2).obj Y

/-- Native single-complex comparisons retain the actual mapped coefficient object. -/
def originalHomologyIso : ((P.mapHomologicalComplex (.up ℕ)).obj K).homology 2 ≅ P.obj Y :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.up ℕ) 2).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℕ) 2).app Y) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℕ) 2 (P.obj Y)

/-- The original coefficient is the inverse of the native integer-module identification. -/
abbrev originalCoefficient : P.obj Y := restrictedYIsoTorsion.inv

/-- The original restricted coefficient is nonzero on the original three-torsion module. -/
theorem originalCoefficient_ne_zero : originalCoefficient ≠ 0 := by
  intro h
  have hi := restrictedYIsoTorsion.inv_hom_id
  change originalCoefficient ≫ restrictedYIsoTorsion.hom = 𝟙 torsion at hi
  rw [h, zero_comp] at hi
  have hx := congrArg (fun f : torsion ⟶ torsion => f (1 : ZMod 3)) hi
  change (0 : ZMod 3) = 1 at hx
  exact (by decide : (1 : ZMod 3) ≠ 0) hx.symm

/-- The original homology class is defined before its reader is evaluated. -/
def originalClass : ((P.mapHomologicalComplex (.up ℕ)).obj K).homology 2 :=
  originalHomologyIso.inv originalCoefficient

/-- The native homology comparison reads the same original coefficient. -/
theorem originalClass_read : originalHomologyIso.hom originalClass = originalCoefficient := by
  have h := congrArg (fun f : P.obj Y ⟶ P.obj Y => f originalCoefficient)
    originalHomologyIso.inv_hom_id
  exact h

/-- The original single-complex homology class is nonzero before source comparison. -/
theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact originalCoefficient_ne_zero (by
    simpa only [h, map_zero] using originalClass_read.symm)

/-- The original degree-zero reader uses the same native unit. -/
def originalReader : ((P.mapHomologicalComplex (.up ℕ)).obj K).homology 2 ⟶
    (P.rightDerived 0).obj Y := originalHomologyIso.hom ≫ P.toRightDerivedZero.app Y

/-- Cochain degree two and derived degree zero retain the original coefficient. -/
theorem originalReader_characteristic :
    originalReader ≫ P.rightDerivedZeroIsoSelf.hom.app Y = originalHomologyIso.hom := by
  change (originalHomologyIso.hom ≫ P.rightDerivedZeroIsoSelf.inv.app Y) ≫
    P.rightDerivedZeroIsoSelf.hom.app Y = originalHomologyIso.hom
  simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]

/-- The original derived-degree-zero reader does not annihilate the original class. -/
theorem originalReader_class_ne_zero : originalReader originalClass ≠ 0 := by
  intro h
  have hc := congrArg (fun f => f originalClass) originalReader_characteristic
  change P.rightDerivedZeroIsoSelf.hom.app Y (originalReader originalClass) =
    originalHomologyIso.hom originalClass at hc
  rw [h, map_zero, originalClass_read] at hc
  exact originalCoefficient_ne_zero hc.symm

/-- The canonical source-change reader retains the original target unit. -/
theorem exactSource_reader_characteristic :
    cochainReaderExactSourceTransport S P T (𝟙 P) (.up ℕ) 2 K 0 Y originalReader =
      originalHomologyIso.hom ≫ T.toRightDerivedZero.app (S.obj Y) := by
  simpa only [originalReader, Category.comp_id, Category.id_comp] using
    cochainReaderExactSourceTransport_unit S P T (𝟙 P) (.up ℕ) 2 K Y
      originalHomologyIso.hom

/-- The same source reader satisfies actual exact-target interchange. -/
theorem exactSource_exactTarget_reader_interchange :
    Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 P
        ThreeTargetsNonflatPresentation.G K 0 Y originalReader ≫
        (rightDerivedExactSourceMap S (P ⋙ ThreeTargetsNonflatPresentation.G)
          (T ⋙ ThreeTargetsNonflatPresentation.G)
          (Functor.whiskerRight (𝟙 P) ThreeTargetsNonflatPresentation.G) 0).app Y =
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) 2
          ThreeTargetsNonflatPresentation.G).app ((P.mapHomologicalComplex (.up ℕ)).obj K)).hom ≫
        ThreeTargetsNonflatPresentation.G.map
          (cochainReaderExactSourceTransport S P T (𝟙 P) (.up ℕ) 2 K 0 Y originalReader) ≫
        (T.rightDerivedCompIso ThreeTargetsNonflatPresentation.G 0).inv.app (S.obj Y) :=
  cochainReaderExactSourceTransport_target_interchange S P T (𝟙 P)
    ThreeTargetsNonflatPresentation.G (.up ℕ) 2 K 0 Y originalReader

/-- The source degree-zero connecting map is zero, with its target vanishing earned natively. -/
theorem source_connecting_zero (Z : ShortComplex.ShortExactSequences C₃) :
    (Functor.rightDerivedConnecting P 0).app Z = 0 :=
  (source_positive_isZero 0 Z.obj.X₁).eq_of_tgt _ _

end MathlibExtTest.NoninjectiveExactSourceReader
