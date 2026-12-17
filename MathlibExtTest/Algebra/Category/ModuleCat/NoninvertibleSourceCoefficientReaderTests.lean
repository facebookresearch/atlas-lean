/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderModelDiagramNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeTargetsNonflatPresentationTests

/-!
# A noninvertible source coefficient on the original nonflat presentation reader

Scalar three is a natural endomorphism of the representable coefficient
functor Hom(ZMod 3,-). Its component at the original coefficient object is
zero, so this natural transformation is not invertible. Its mapped cochain
and ordinary derived maps are scalar three in every degree.

The same original degree-two cochain class and degree-one derived boundary
are annihilated. Their specified reader square transports through the exact
integer-module target and through simultaneous source and target coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uI

namespace MathlibExtTest.NoninvertibleSourceCoefficientReader

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open ThreeTargetsNonflatPresentation

/-- Scalar three acts on the original coefficient functor itself. -/
def sourceThree : T ⟶ T := (3 : ℕ) • 𝟙 T

/-- Its map on any cochain model is the scalar-three cochain map. -/
theorem sourceThree_mapHomologicalComplex {I : Type uI} (c : ComplexShape I)
    (K : HomologicalComplex C c) :
    (NatTrans.mapHomologicalComplex sourceThree c).app K =
      (3 : ℕ) • 𝟙 ((T.mapHomologicalComplex c).obj K) := by
  ext j
  rfl

/-- Scalar three acts on mapped-complex homology in every cochain degree. -/
theorem sourceThree_homologyMap {I : Type uI} (c : ComplexShape I)
    (K : HomologicalComplex C c) (i : I) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex sourceThree c).app K) i =
      (3 : ℕ) • 𝟙 (((T.mapHomologicalComplex c).obj K).homology i) := by
  change (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} c i).map _ = _
  rw [sourceThree_mapHomologicalComplex, Functor.map_nsmul, Functor.map_id]

/-- The native derived transformation is scalar three in every ordinary derived degree. -/
theorem sourceThree_rightDerived (n : ℕ) (X : C) :
    (NatTrans.rightDerived sourceThree n).app X =
      (3 : ℕ) • 𝟙 ((T.rightDerived n).obj X) := by
  change (HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (.up ℕ) n).map
      ((HomotopyCategory.quotient AddCommGrpCat.{0} (.up ℕ)).map
        ((NatTrans.mapHomologicalComplex sourceThree (.up ℕ)).app
          (injectiveResolution X).cocomplex)) = _
  rw [sourceThree_mapHomologicalComplex, Functor.map_nsmul, Functor.map_id,
    Functor.map_nsmul, Functor.map_id]

/-- The source coefficient component at the original nonflat object is zero. -/
theorem sourceThree_torsion_zero : sourceThree.app torsion = 0 := by
  have h := congrArg (fun f => T.map f) torsion_scalar_three_zero
  change T.map ((3 : ℕ) • 𝟙 torsion) = T.map 0 at h
  rw [Functor.map_nsmul, Functor.map_id, Functor.map_zero] at h
  exact h

/-- This source coefficient is not invertible on the original coefficient functor. -/
theorem sourceThree_not_isIso : ¬ IsIso sourceThree := by
  intro h
  letI := h
  have hid : 𝟙 (T.obj torsion) = 0 := by
    apply (cancel_mono (sourceThree.app torsion)).mp
    simp only [sourceThree_torsion_zero, comp_zero, zero_comp]
  have hi := congrArg (fun f : T.obj torsion ⟶ T.obj torsion => f (𝟙 torsion)) hid
  change (𝟙 torsion : torsion ⟶ torsion) = 0 at hi
  have hz := congrArg (fun f => f (1 : ZMod 3)) hi
  change (1 : ZMod 3) = 0 at hz
  exact (by decide : (1 : ZMod 3) ≠ 0) hz

/-- Any original cochain-to-derived reader commutes with this source coefficient. -/
theorem sourceThree_reader_square {I : Type uI} (c : ComplexShape I)
    (K : HomologicalComplex C c) (i : I) (n : ℕ) (X : C)
    (r : ((T.mapHomologicalComplex c).obj K).homology i ⟶ (T.rightDerived n).obj X) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex sourceThree c).app K) i ≫ r =
      r ≫ (NatTrans.rightDerived sourceThree n).app X := by
  rw [sourceThree_homologyMap, sourceThree_rightDerived]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- The source coefficient kills the same original mapped-complex homology class. -/
theorem sourceThree_kills_originalPresentationClass :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex sourceThree (.up ℕ)).app presentation) 2
        originalPresentationClass = 0 := by
  rw [sourceThree_homologyMap]
  change (3 : ℕ) • originalPresentationClass = 0
  have h : (3 : ℕ) • (𝟙 torsion : torsion ⟶ torsion) = 0 := torsion_scalar_three_zero
  dsimp only [originalPresentationClass]
  rw [← map_nsmul, ← map_nsmul, h, map_zero, map_zero]

/-- The same source coefficient kills the original nonzero ordinary derived boundary. -/
theorem sourceThree_kills_originalBoundary :
    (NatTrans.rightDerived sourceThree 1).app integers (boundary identityClass) = 0 := by
  have h := congrArg (fun f => f originalPresentationClass)
    (sourceThree_reader_square (.up ℕ) presentation 2 1 integers presentationBoundaryReader)
  change presentationBoundaryReader
      (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex sourceThree (.up ℕ)).app presentation) 2
        originalPresentationClass) =
    (NatTrans.rightDerived sourceThree 1).app integers
      (presentationBoundaryReader originalPresentationClass) at h
  rw [sourceThree_kills_originalPresentationClass, map_zero,
    originalPresentationClass_boundary] at h
  exact h.symm

/-- Exact target transport retains this source-coefficient square with degrees two and one. -/
theorem sourceThree_exactTarget_reader_square :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (Functor.whiskerRight sourceThree ThreeTargetsNonflatPresentation.G) (.up ℕ)).app
          presentation) 2 ≫
        Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T
          ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader =
      Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T
          ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader ≫
        (NatTrans.rightDerived
          (Functor.whiskerRight sourceThree ThreeTargetsNonflatPresentation.G) 1).app integers :=
  Functor.cochainDerivedReaderTargetTransport_source_naturality (.up ℕ) 2 T T
    ThreeTargetsNonflatPresentation.G sourceThree presentation 1 integers
    presentationBoundaryReader presentationBoundaryReader
    (sourceThree_reader_square (.up ℕ) presentation 2 1 integers presentationBoundaryReader)

/-- The actual exact-target reader remains nonzero after the original nonflat coefficient. -/
theorem exactTarget_presentationBoundaryReader_ne_zero :
    Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T
      ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader ≠ 0 := by
  intro h
  have hr := (Functor.cochainDerivedReaderTargetTransport_eq_zero_iff (.up ℕ) 2 T
    ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader).mp h
  exact presentationBoundaryReader_nonzero (by simp [hr])

/-- Simultaneous noninvertible source and target coefficients retain the same original reader. -/
theorem sourceThree_targetThree_mixed_reader_square :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (Functor.whiskerRight sourceThree ThreeTargetsNonflatPresentation.G ≫
            Functor.whiskerLeft T ThreeTargetsNonflatPresentation.targetThree) (.up ℕ)).app
          presentation) 2 ≫
        Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T
          ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader =
      Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T
          ThreeTargetsNonflatPresentation.G presentation 1 integers presentationBoundaryReader ≫
        (NatTrans.rightDerived
          (Functor.whiskerRight sourceThree ThreeTargetsNonflatPresentation.G ≫
            Functor.whiskerLeft T ThreeTargetsNonflatPresentation.targetThree) 1).app integers :=
  Functor.cochainDerivedReaderTargetTransport_mixed_naturality (.up ℕ) 2 T T
    ThreeTargetsNonflatPresentation.G sourceThree presentation 1 integers
    presentationBoundaryReader ThreeTargetsNonflatPresentation.G
    ThreeTargetsNonflatPresentation.targetThree presentationBoundaryReader
    (sourceThree_reader_square (.up ℕ) presentation 2 1 integers presentationBoundaryReader)

end MathlibExtTest.NoninvertibleSourceCoefficientReader
