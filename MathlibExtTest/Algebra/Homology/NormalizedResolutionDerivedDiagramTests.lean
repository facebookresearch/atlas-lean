/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionDerivedDiagram
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Integer diagrams with nonflat tensor coefficients

The integer endomorphisms of the free rank-one module form a genuine single-object diagram.
Its constant augmented simplicial objects have native extra degeneracies and projective raw
terms. The coefficient functor tensors with ZMod 6. Multiplication by two is injective before
this functor and kills the nonzero tensor represented by three afterwards.

Degree-zero homology classes are formed from actual Moore-projected raw tensors, before any
derived comparison. Their detector is the native homology cokernel descent of the actual
mapped augmentation. The diagram comparison computes the derived action as two on the unit
class and zero on the class represented by three. A coefficient-three transformation and
reindexing from a larger object universe exercise the two coherence statements.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicTopology
  Opposite TensorProduct

namespace NormalizedResolutionDerivedDiagramTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev Q : C := ModuleCat.of ℤ (ZMod 6)
private abbrev J := SingleObj ℤ
private instance : Category J := SingleObj.category ℤ
private abbrev j₀ : J := SingleObj.star ℤ

private instance (n : ℕ) : OfNat (j₀ ⟶ j₀) n := inferInstanceAs (OfNat ℤ n)

private abbrev integerAction : J ⥤ C where
  obj _ := Z
  map m := ModuleCat.ofHom ((show ℤ from m) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  map_id j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((show ℤ from (𝟙 j : j ⟶ j)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = x
    have hj : (show ℤ from (𝟙 j : j ⟶ j)) = 1 := rfl
    rw [hj]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
  map_comp m n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((show ℤ from n) * (show ℤ from m)) • x =
      (show ℤ from n) • ((show ℤ from m) • x)
    exact mul_smul _ _ _

private abbrev P := integerAction ⋙ (SimplicialObject.Augmented.const (C := C))
private abbrev Y := P.obj j₀

private lemma raw_projective (j : J) (n : ℕ) :
    Projective ((P.obj j).left.obj (op (SimplexCategory.mk n))) := by
  change Projective Z
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)

private def ed (j : J) : SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped (𝟭 C) (P.obj j)) :=
  (SimplicialObject.Augmented.ExtraDegeneracy.const Z).map (𝟭 C)

private abbrev R : ProjectiveResolution Y.right :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
    (𝟭 C) Y (raw_projective j₀) (ed j₀)

private abbrev N := NormalizedAugmentation.complex Y
private abbrev A := (alternatingFaceMapComplex C).obj Y.left
private abbrev H : C ⥤ C := tensorLeft Q
private abbrev K := (H.mapHomologicalComplex (ComplexShape.down ℕ)).obj N

private def normalOne : N.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex Y.left).f 0).hom (1 : Z)

private lemma inclusion_one : ((inclusionOfMooreComplexMap Y.left).f 0).hom normalOne =
    (1 : Z) := by
  have h := congrArg (fun f : A ⟶ A => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Y.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex Y.left).f 0 ≫
      (inclusionOfMooreComplexMap Y.left).f 0 = 𝟙 (A.X 0) := by
    simpa only [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] using! h
  exact ConcreteCategory.congr_hom h' (1 : Z)

private lemma augmentation_one : (R.π.f 0).hom normalOne = (1 : Z) := by
  dsimp only [R, SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy,
    NormalizedAugmentation.augmentation]
  rw [HomologicalComplex.comp_f, AlternatingFaceMapComplex.ε_app_f_zero]
  change (Y.hom.app (op (SimplexCategory.mk 0))).hom
    (((inclusionOfMooreComplexMap Y.left).f 0).hom normalOne) = (1 : Z)
  rw [inclusion_one]
  rfl

private def cycleDetector : K.cycles 0 ⟶ Q :=
  K.iCycles 0 ≫ H.map (R.π.f 0) ≫ (ρ_ Q).hom

private lemma cycleDetector_boundary : K.toCycles 1 0 ≫ cycleDetector = 0 := by
  dsimp only [cycleDetector]
  rw [← Category.assoc, HomologicalComplex.toCycles_i]
  change H.map (N.d 1 0) ≫ H.map (R.π.f 0) ≫ (ρ_ Q).hom = 0
  rw [← Category.assoc, ← H.map_comp, R.complex_d_comp_π_f_zero,
    H.map_zero, CategoryTheory.zero_comp]

private def detector : K.homology 0 ⟶ Q :=
  (K.homologyIsCokernel 1 0 (by simp)).desc
    (CokernelCofork.ofπ cycleDetector cycleDetector_boundary)

private lemma π_detector : K.homologyπ 0 ≫ detector = cycleDetector :=
  Cofork.IsColimit.π_desc (K.homologyIsCokernel 1 0 (by simp))

private def classOf (a : Q) : K.homology 0 :=
  (K.homologyπ 0).hom ((ChainComplex.cycles₀Iso K).inv.hom (a ⊗ₜ[ℤ] normalOne))

private lemma detector_class (a : Q) : detector.hom (classOf a) = a := by
  have h : (ChainComplex.cycles₀Iso K).inv ≫ K.homologyπ 0 ≫ detector =
      H.map (R.π.f 0) ≫ (ρ_ Q).hom := by
    rw [π_detector]
    change (ChainComplex.cycles₀Iso K).inv ≫
      (ChainComplex.cycles₀Iso K).hom ≫ H.map (R.π.f 0) ≫ (ρ_ Q).hom = _
    simpa only [Iso.inv_hom_id_assoc]
  have hv := ConcreteCategory.congr_hom h (a ⊗ₜ[ℤ] normalOne)
  change detector.hom (classOf a) =
    (ρ_ Q).hom.hom ((Q ◁ R.π.f 0).hom (a ⊗ₜ[ℤ] normalOne)) at hv
  rw [ModuleCat.hom_whiskerLeft, LinearMap.lTensor_tmul, augmentation_one,
    ModuleCat.MonoidalCategory.hom_hom_rightUnitor] at hv
  simpa only [TensorProduct.rid_tmul, one_smul] using hv

private lemma class_zsmul (m : ℤ) (a : Q) : classOf (m • a) = m • classOf a := by
  dsimp only [classOf]
  rw [← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul]

private lemma class_zero : classOf (0 : Q) = 0 := by
  simp only [classOf, zero_tmul, map_zero]

private lemma simplicial_scalar (m : ℤ) :
    (P.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)).left = m • 𝟙 Y.left := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [P, integerAction, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply]

private lemma normalized_scalar (m : ℤ) :
    (normalizedMooreComplex C).map (P.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)).left = m • 𝟙 N := by
  apply (cancel_mono (inclusionOfMooreComplexMap Y.left)).mp
  calc
    _ = inclusionOfMooreComplexMap Y.left ≫
        (alternatingFaceMapComplex C).map (P.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)).left :=
      (inclusionOfMooreComplex C).naturality _
    _ = inclusionOfMooreComplexMap Y.left ≫ (m • 𝟙 A) := by
      rw [simplicial_scalar, CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
    _ = _ := by
      simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]

private abbrev T := NormalizedResolutionDerivedDiagram.homologyDiagram P H 0
private def e := NormalizedResolutionDerivedDiagram.leftDerivedIso
  (𝟭 C) P raw_projective ed H 0

private lemma homology_scalar (m : ℤ) :
    T.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀) = m • 𝟙 (K.homology 0) := by
  change (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) 0).map
    ((H.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((normalizedMooreComplex C).map (P.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)).left)) = _
  rw [normalized_scalar, CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

@[reassoc]
private lemma comparison_scalar (m : ℤ) :
    e.inv.app j₀ ≫ (H.leftDerived 0).map
      (integerAction.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)) ≫ e.hom.app j₀ =
      T.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀) := by
  have hn : (H.leftDerived 0).map
        (integerAction.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)) ≫ e.hom.app j₀ =
      e.hom.app j₀ ≫ T.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀) :=
    e.hom.naturality (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)
  calc
    _ = e.inv.app j₀ ≫
        (e.hom.app j₀ ≫ T.map (X := j₀) (Y := j₀) (m : j₀ ⟶ j₀)) :=
      congrArg (fun k => e.inv.app j₀ ≫ k) hn
    _ = _ := Iso.inv_hom_id_app_assoc e j₀ _

private def coefficientThree : Q ⟶ Q := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private def α : H ⟶ H := (tensoringLeft C).map coefficientThree
private abbrev S := P ⋙ SimplicialObject.Augmented.point ⋙ H.leftDerived 0

private def tensorThree : H.obj Z := (3 : Q) ⊗ₜ[ℤ] (1 : Z)

private lemma tensorThree_nonzero : tensorThree ≠ 0 := by
  intro h
  have hh := congrArg (ρ_ Q).hom.hom h
  rw [map_zero] at hh
  change (ρ_ Q).hom.hom ((3 : Q) ⊗ₜ[ℤ] (1 : Z)) = 0 at hh
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at hh
  exact (by decide : (3 : Q) ≠ 0) hh

private lemma tensorThree_killed :
    (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀))).hom tensorThree = 0 := by
  change (Q ◁ integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀)).hom
    ((3 : Q) ⊗ₜ[ℤ] (1 : Z)) = 0
  rw [ModuleCat.hom_whiskerLeft, LinearMap.lTensor_tmul]
  simp only [integerAction, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply]
  change (3 : Q) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : Z)) = 0
  rw [TensorProduct.tmul_smul]
  have h : (2 : ℤ) • (3 : Q) = 0 := by decide
  rw [h, zero_tmul]

/-- Multiplication by two is injective on the actual integer augmentation point. -/
example : Function.Injective (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀)).hom := by
  intro x y h
  have hm : (2 : ℤ) * x = 2 * y := by
    simpa only [integerAction, ModuleCat.hom_ofHom, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul] using h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hm

/-- The tensor coefficient functor kills an actual nonzero input tensor. -/
example : tensorThree ≠ 0 ∧
    (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀))).hom tensorThree = 0 :=
  ⟨tensorThree_nonzero, tensorThree_killed⟩

/-- Thus the coefficient functor fails to preserve this injection; its exactness is not
an available premise for the diagram comparison. -/
example : ¬ Mono (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀))) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective
    (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀)))).mp h
  have he : (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀))).hom
      tensorThree =
      (H.map (integerAction.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀))).hom 0 := by
    rw [tensorThree_killed, map_zero]
  exact tensorThree_nonzero (hi he)

/-- The Moore-projected raw unit has actual augmentation value one. -/
example : (R.π.f 0).hom normalOne = (1 : Z) := augmentation_one

/-- The independently projected unit class is nonzero in normalized coefficient homology. -/
example : detector.hom (classOf (1 : Q)) = 1 ∧ classOf (1 : Q) ≠ 0 := by
  refine ⟨detector_class _, ?_⟩
  intro h
  have hh := detector_class (1 : Q)
  rw [h, map_zero] at hh
  exact (by decide : (0 : Q) ≠ 1) hh

/-- The independently projected class represented by three is also nonzero. -/
example : detector.hom (classOf (3 : Q)) = 3 ∧ classOf (3 : Q) ≠ 0 := by
  refine ⟨detector_class _, ?_⟩
  intro h
  have hh := detector_class (3 : Q)
  rw [h, map_zero] at hh
  exact (by decide : (0 : Q) ≠ 3) hh

/-- The literal diagram homology map sends the unit class to the nonzero value two. -/
example : detector.hom
    ((T.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀)).hom (classOf (1 : Q))) = (2 : Q) := by
  rw [homology_scalar]
  change detector.hom ((2 : ℤ) • classOf (1 : Q)) = (2 : Q)
  rw [LinearMap.map_smul, detector_class]
  decide

/-- The same literal map kills the nonzero class represented by three. -/
example : (T.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀)).hom (classOf (3 : Q)) = 0 := by
  rw [homology_scalar]
  change (2 : ℤ) • classOf (3 : Q) = 0
  rw [← class_zsmul]
  have h : (2 : ℤ) • (3 : Q) = 0 := by decide
  rw [h, class_zero]

/-- The derived action, transported through the new diagram comparison, has value two on
that independently formed unit class. -/
example : (e.inv.app j₀ ≫ S.map (X := j₀) (Y := j₀) (2 : j₀ ⟶ j₀) ≫ e.hom.app j₀ ≫ detector).hom
    (classOf (1 : Q)) = (2 : Q) := by
  rw [comparison_scalar_assoc, homology_scalar]
  change detector.hom ((2 : ℤ) • classOf (1 : Q)) = (2 : Q)
  rw [LinearMap.map_smul, detector_class]
  decide

/-- The coefficient-three map is nonidentity and has a nonzero actual pure-tensor value. -/
example : ((α.app Z) ≫ (ρ_ Q).hom).hom ((1 : Q) ⊗ₜ[ℤ] (1 : Z)) = (3 : Q) := by
  change (ρ_ Q).hom.hom ((coefficientThree ▷ Z).hom ((1 : Q) ⊗ₜ[ℤ] (1 : Z))) = 3
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  decide

/-- This nonidentity coefficient transformation satisfies the actual derived comparison
square on the whole integer-indexed diagram. -/
example : Functor.whiskerLeft (P ⋙ SimplicialObject.Augmented.point)
      (NatTrans.leftDerived α 0) ≫ e.hom =
    e.hom ≫ Functor.whiskerLeft
      (P ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C)
      (Functor.whiskerRight (α.mapHomologicalComplex (ComplexShape.down ℕ))
        (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) 0)) :=
  NormalizedResolutionDerivedDiagram.leftDerivedIso_coefficient_naturality
    (𝟭 C) P raw_projective ed α 0

/-- Reindexing from a larger object universe uses the same comparison components. -/
example : NormalizedResolutionDerivedDiagram.leftDerivedIso (𝟭 C)
      ((Functor.const (Discrete PUnit.{1})).obj j₀ ⋙ P)
      (fun _ => raw_projective j₀) (fun _ => ed j₀) H 0 =
    Functor.isoWhiskerLeft ((Functor.const (Discrete PUnit.{1})).obj j₀) e :=
  NormalizedResolutionDerivedDiagram.leftDerivedIso_precomp
    (𝟭 C) P raw_projective ed ((Functor.const (Discrete PUnit.{1})).obj j₀) H 0

end NormalizedResolutionDerivedDiagramTests

end
