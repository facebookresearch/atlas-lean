/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.Opposite

/-!
# The injective-resolution input to the Grothendieck construction

For additive functors `F : A ⥤ B` and `G : B ⥤ C`, the first input to a
Cartan–Eilenberg construction is the nonnegative complex `F(I)` associated
to an injective resolution `I` of `X`. Its degree-`q` homology is `R^q F(X)`.
It need not be a resolution of `F(X)`.

The maps below retain the resolution map and its augmentation. Opposites
turn this cochain input into a chain input for projective Cartan–Eilenberg
resolutions. The acyclicity lemmas express the condition on its terms,
including the case implied by an exact left adjoint.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  (F : A ⥤ B) [F.Additive]

/-- The complex whose homology supplies the inner derived functors. -/
def resolutionInput {X : A} (I : InjectiveResolution X) : CochainComplex B ℕ :=
  (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex

/-- The input map associated to an augmentation-compatible resolution map. -/
def resolutionInputMap {X Y : A} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    resolutionInput F I ⟶ resolutionInput F J :=
  (F.mapHomologicalComplex (.up ℕ)).map φ.hom

@[simp]
lemma resolutionInputMap_f {X Y : A} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f)
    (q : ℕ) :
    (resolutionInputMap F φ).f q = F.map (φ.hom.f q) := rfl

/-- The degree-zero map induced by the resolution augmentation. -/
def inputAugmentationZero {X : A} (I : InjectiveResolution X) :
    F.obj X ⟶ (resolutionInput F I).X 0 :=
  F.map (I.ι.f 0)

@[reassoc]
lemma inputAugmentationZero_d {X : A} (I : InjectiveResolution X) :
    inputAugmentationZero F I ≫ (resolutionInput F I).d 0 1 = 0 := by
  change F.map (I.ι.f 0) ≫ F.map (I.cocomplex.d 0 1) = 0
  rw [← F.map_comp, I.ι_f_zero_comp_complex_d, F.map_zero]

/-- Coefficient maps commute with the same degree-zero augmentation. -/
@[reassoc]
lemma inputAugmentationZero_naturality {X Y : A}
    {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom I J f) :
    F.map f ≫ inputAugmentationZero F J =
      inputAugmentationZero F I ≫ (resolutionInputMap F φ).f 0 := by
  have h : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ J.ι.f 0 :=
    (φ.ι_f_zero_comp_hom_f_zero).trans
      (congrArg (fun a => a ≫ J.ι.f 0) (CochainComplex.single₀_map_f_zero f))
  exact (F.map_comp f (J.ι.f 0)).symm.trans
    ((congrArg F.map h.symm).trans (F.map_comp (I.ι.f 0) (φ.hom.f 0)))

variable [HasInjectiveResolutions A]

/-- Homology of the input is the ordinary derived functor of `F`. -/
def inputHomologyIso {X : A} (I : InjectiveResolution X) (q : ℕ) :
    (resolutionInput F I).homology q ≅ (F.rightDerived q).obj X :=
  (I.isoRightDerivedObj F q).symm

/-- The page input retains the coefficient map after taking homology. -/
@[reassoc]
lemma inputHomologyIso_naturality {X Y : A}
    {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom I J f) (q : ℕ) :
    HomologicalComplex.homologyMap (resolutionInputMap F φ) q ≫
        (inputHomologyIso F J q).hom =
      (inputHomologyIso F I q).hom ≫ (F.rightDerived q).map f := by
  have h : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ J.ι.f 0 :=
    (φ.ι_f_zero_comp_hom_f_zero).trans
      (congrArg (fun a => a ≫ J.ι.f 0) (CochainComplex.single₀_map_f_zero f))
  exact (InjectiveResolution.isoRightDerivedObj_inv_naturality
    f I J φ.hom h F q).symm

/-- The chain input in `Bᵒᵖ` used by the projective construction. -/
def oppositeResolutionInput {X : A} (I : InjectiveResolution X) :
    ChainComplex Bᵒᵖ ℕ :=
  (resolutionInput F I).op

/-- Opposites reverse the coefficient map before resolving the chain input. -/
def oppositeResolutionInputMap {X Y : A} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    oppositeResolutionInput F J ⟶ oppositeResolutionInput F I :=
  (HomologicalComplex.opFunctor B (.up ℕ)).map (resolutionInputMap F φ).op

@[simp]
lemma oppositeResolutionInputMap_f {X Y : A} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f)
    (q : ℕ) :
    (oppositeResolutionInputMap F φ).f q = (F.map (φ.hom.f q)).op := rfl

/-- The opposite homology comparison carries the ordinary derived object. -/
def oppositeInputHomologyIso {X : A} (I : InjectiveResolution X) (q : ℕ) :
    (oppositeResolutionInput F I).homology q ≅ op ((F.rightDerived q).obj X) :=
  (resolutionInput F I).homologyOp q ≪≫ (I.isoRightDerivedObj F q).op

variable (G : B ⥤ C) [G.Additive] [HasInjectiveResolutions B]

/-- The Grothendieck condition supplies positive-derived vanishing on
every term of the complex used in the Cartan–Eilenberg construction. -/
lemma input_terms_right_acyclic
    (hFG : ∀ T : A, Injective T → ∀ p : ℕ,
      IsZero ((G.rightDerived (p + 1)).obj (F.obj T)))
    {X : A} (I : InjectiveResolution X) (q p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj ((resolutionInput F I).X q)) :=
  hFG (I.cocomplex.X q) (I.injective q) p

/-- Injective preservation implies the required acyclicity; exactness of
`F` is unnecessary for this implication. -/
lemma input_terms_right_acyclic_of_preservesInjectives
    [F.PreservesInjectiveObjects] {X : A} (I : InjectiveResolution X) (q p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj ((resolutionInput F I).X q)) := by
  letI : Injective (F.obj (I.cocomplex.X q)) := F.injective_obj (I.cocomplex.X q)
  exact G.isZero_rightDerived_obj_injective_succ p (F.obj (I.cocomplex.X q))

/-- An exact left adjoint implies the condition for its right adjoint. -/
lemma input_terms_right_acyclic_of_adjunction
    {L : B ⥤ A} (adj : L ⊣ F) [L.PreservesMonomorphisms]
    {X : A} (I : InjectiveResolution X) (q p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj ((resolutionInput F I).X q)) := by
  letI : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  exact input_terms_right_acyclic_of_preservesInjectives F G I q p

end CategoryTheory.Grothendieck
