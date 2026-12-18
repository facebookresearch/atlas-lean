/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOne
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor

/-!
# Naturality of the derived sequential-limit comparison

The cofree limit charts commute with morphisms of inverse sequences. Naturality of the
right-derived connecting transformation then makes the first-derived-limit comparison a
natural isomorphism. Its inverse retains the sequential difference cokernel projection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite

universe u v w w'

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The cofree limit chart commutes with every inverse-sequence morphism. -/
@[reassoc]
theorem sequentialCofreeLimitProductIso_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeFunctor C).map α) ≫
        (sequentialCofreeLimitProductIso C Y).hom =
      (sequentialCofreeLimitProductIso C X).hom ≫ sequentialProductMap α := by
  apply Pi.hom_ext
  intro n
  have h := congr_app (sequentialDiscreteInclusion.ranCounit.naturality
    (whiskerLeft sequentialDiscreteInclusion α)) (Discrete.mk (op n))
  change ((sequentialCofreeFunctor C).map α).app (op n) ≫
      (sequentialDiscreteInclusion.ranCounit.app
        ((sequentialRestriction C).obj Y)).app (Discrete.mk (op n)) =
    (sequentialDiscreteInclusion.ranCounit.app
      ((sequentialRestriction C).obj X)).app (Discrete.mk (op n)) ≫ α.app (op n) at h
  simpa only [Category.assoc, sequentialProductMap_π,
    sequentialCofreeLimitProductIso_hom_π,
    sequentialCofreeLimitProductIso_hom_π_assoc, limMap_π_assoc] using
    congrArg (fun f => limit.π ((sequentialCofreeFunctor C).obj X) (op n) ≫ f) h

/-- Deleting the initial zero coordinate commutes with coefficient maps. -/
@[reassoc]
theorem sequentialCofreeShiftProductIso_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialProductMap (sequentialCofreeShiftMap C α) ≫
        (sequentialCofreeShiftProductIso C Y).hom =
      (sequentialCofreeShiftProductIso C X).hom ≫ sequentialProductMap α := by
  apply Pi.hom_ext
  intro n
  simpa only [Category.assoc, sequentialCofreeShiftProductIso_hom_π,
    sequentialCofreeShiftProductIso_hom_π_assoc, sequentialProductMap_π] using
    (rfl : Pi.π (fun i : ℕ => (sequentialCofreeShift C X).obj (op i)) (n + 1) ≫
        α.app (op n) = Pi.π _ (n + 1) ≫ α.app (op n))

/-- The second cofree limit chart retains the same coefficient map. -/
@[reassoc]
theorem sequentialCofreeSecondLimitProductIso_naturality
    {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeSecondFunctor C).map α) ≫
        (sequentialCofreeSecondLimitProductIso C Y).hom =
      (sequentialCofreeSecondLimitProductIso C X).hom ≫ sequentialProductMap α := by
  change (lim (J := ℕᵒᵖ) (C := C)).map
      ((sequentialCofreeFunctor C).map (sequentialCofreeShiftMap C α)) ≫
        ((sequentialCofreeLimitProductIso C (sequentialCofreeShift C Y)).hom ≫
          (sequentialCofreeShiftProductIso C Y).hom) =
    ((sequentialCofreeLimitProductIso C (sequentialCofreeShift C X)).hom ≫
      (sequentialCofreeShiftProductIso C X).hom) ≫ sequentialProductMap α
  calc
    _ = ((sequentialCofreeLimitProductIso C (sequentialCofreeShift C X)).hom ≫
          sequentialProductMap (sequentialCofreeShiftMap C α)) ≫
        (sequentialCofreeShiftProductIso C Y).hom := by
      rw [← Category.assoc, sequentialCofreeLimitProductIso_naturality]
    _ = (sequentialCofreeLimitProductIso C (sequentialCofreeShift C X)).hom ≫
        ((sequentialCofreeShiftProductIso C X).hom ≫ sequentialProductMap α) := by
      rw [Category.assoc, sequentialCofreeShiftProductIso_naturality]
    _ = _ := (Category.assoc _ _ _).symm

section Derived

variable [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]

/-- The degree-zero unit and the derived connecting map commute with cofree resolution maps. -/
@[reassoc]
theorem sequentialCofreeDerivedConnecting_naturality
    {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeSecondFunctor C).map α) ≫
        sequentialCofreeDerivedConnecting C Y =
      sequentialCofreeDerivedConnecting C X ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α := by
  let F := lim (J := ℕᵒᵖ) (C := C)
  let S : (ShortComplex.isShortExact (ℕᵒᵖ ⥤ C)).FullSubcategory :=
    ⟨sequentialCofreeResolution C X, sequentialCofreeResolution_shortExact C X⟩
  let T : (ShortComplex.isShortExact (ℕᵒᵖ ⥤ C)).FullSubcategory :=
    ⟨sequentialCofreeResolution C Y, sequentialCofreeResolution_shortExact C Y⟩
  let φ : S ⟶ T := ObjectProperty.homMk ((sequentialCofreeResolutionFunctor C).map α)
  let dX := RightDerivedDelta.RDdelta F 0 S.obj S.property
    (injectiveResolution S.obj.X₁) (injectiveResolution S.obj.X₃)
  let dY := RightDerivedDelta.RDdelta F 0 T.obj T.property
    (injectiveResolution T.obj.X₁) (injectiveResolution T.obj.X₃)
  have hδ := (F.rightDerivedConnecting 0).naturality φ
  change (F.rightDerived 0).map ((sequentialCofreeSecondFunctor C).map α) ≫ dY =
    dX ≫ (F.rightDerived 1).map α at hδ
  change F.map ((sequentialCofreeSecondFunctor C).map α) ≫
      (F.toRightDerivedZero.app T.obj.X₃ ≫ dY) =
    (F.toRightDerivedZero.app S.obj.X₃ ≫ dX) ≫ (F.rightDerived 1).map α
  calc
    _ = F.toRightDerivedZero.app S.obj.X₃ ≫
        ((F.rightDerived 0).map ((sequentialCofreeSecondFunctor C).map α) ≫ dY) := by
      rw [← Category.assoc, F.toRightDerivedZero.naturality, Category.assoc]
    _ = F.toRightDerivedZero.app S.obj.X₃ ≫
        (dX ≫ (F.rightDerived 1).map α) :=
      congrArg (fun f => F.toRightDerivedZero.app S.obj.X₃ ≫ f) hδ
    _ = _ := (Category.assoc _ _ _).symm

/-- The first-derived-limit comparison commutes with every inverse-sequence morphism. -/
@[reassoc]
theorem sequentialRightDerivedOneIsoLimOne_naturality
    {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α ≫
        (sequentialRightDerivedOneIsoLimOne C Y).hom =
      (sequentialRightDerivedOneIsoLimOne C X).hom ≫ sequentialLimOneMap α := by
  apply (cancel_epi (sequentialCofreeDerivedConnecting C X)).1
  calc
    _ = ((lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeSecondFunctor C).map α) ≫
          sequentialCofreeDerivedConnecting C Y) ≫
        (sequentialRightDerivedOneIsoLimOne C Y).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (sequentialRightDerivedOneIsoLimOne C Y).hom)
        (sequentialCofreeDerivedConnecting_naturality C α).symm
    _ = (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeSecondFunctor C).map α) ≫
        ((sequentialCofreeSecondLimitProductIso C Y).hom ≫ sequentialLimOneπ Y) := by
      rw [Category.assoc, sequentialRightDerivedOneIsoLimOne_connecting]
    _ = ((sequentialCofreeSecondLimitProductIso C X).hom ≫ sequentialProductMap α) ≫
        sequentialLimOneπ Y := by
      rw [← Category.assoc, sequentialCofreeSecondLimitProductIso_naturality]
    _ = (sequentialCofreeSecondLimitProductIso C X).hom ≫
        (sequentialLimOneπ X ≫ sequentialLimOneMap α) := by
      rw [Category.assoc, ← sequentialLimOneπ_comp_map]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ sequentialLimOneMap α)
        (sequentialRightDerivedOneIsoLimOne_connecting C X).symm

/-- First right-derived limit and the sequential difference cokernel are naturally isomorphic. -/
def sequentialRightDerivedOneNatIsoLimOne :
    (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1 ≅ sequentialLimOneFunctor :=
  NatIso.ofComponents (sequentialRightDerivedOneIsoLimOne C)
    (by
      intro X Y α
      exact sequentialRightDerivedOneIsoLimOne_naturality C α)

@[simp]
theorem sequentialRightDerivedOneNatIsoLimOne_hom_app (X : ℕᵒᵖ ⥤ C) :
    (sequentialRightDerivedOneNatIsoLimOne C).hom.app X =
      (sequentialRightDerivedOneIsoLimOne C X).hom := rfl

@[simp]
theorem sequentialRightDerivedOneNatIsoLimOne_inv_app (X : ℕᵒᵖ ⥤ C) :
    (sequentialRightDerivedOneNatIsoLimOne C).inv.app X =
      (sequentialRightDerivedOneIsoLimOne C X).inv := rfl

/-- The inverse comparison retains the same first-derived morphism. -/
@[reassoc]
theorem sequentialRightDerivedOneIsoLimOne_inv_naturality
    {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialLimOneMap α ≫ (sequentialRightDerivedOneIsoLimOne C Y).inv =
      (sequentialRightDerivedOneIsoLimOne C X).inv ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α :=
  (sequentialRightDerivedOneNatIsoLimOne C).inv.naturality α

/-- A derived-limit morphism is the conjugate of its sequential cokernel morphism. -/
theorem sequentialRightDerivedOne_map_eq {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α =
      (sequentialRightDerivedOneIsoLimOne C X).hom ≫ sequentialLimOneMap α ≫
        (sequentialRightDerivedOneIsoLimOne C Y).inv := by
  have h := congrArg (fun f => f ≫ (sequentialRightDerivedOneIsoLimOne C Y).inv)
    (sequentialRightDerivedOneIsoLimOne_naturality C α)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- The inverse comparison carries the cokernel projection to the normalized cofree boundary. -/
@[reassoc]
theorem sequentialLimOneπ_comp_rightDerivedOneIso_inv (X : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ X ≫ (sequentialRightDerivedOneIsoLimOne C X).inv =
      (sequentialCofreeSecondLimitProductIso C X).inv ≫
        sequentialCofreeDerivedConnecting C X := by
  have h := congrArg (fun f => (sequentialCofreeSecondLimitProductIso C X).inv ≫ f ≫
    (sequentialRightDerivedOneIsoLimOne C X).inv)
    (sequentialRightDerivedOneIsoLimOne_connecting C X)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.id_comp, Category.comp_id] using h.symm

/-- The original quotient projection is natural with values in first right-derived limits. -/
@[reassoc]
theorem sequentialLimOneπ_comp_rightDerivedOneIso_inv_naturality
    {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialProductMap α ≫
        (sequentialLimOneπ Y ≫ (sequentialRightDerivedOneIsoLimOne C Y).inv) =
      (sequentialLimOneπ X ≫ (sequentialRightDerivedOneIsoLimOne C X).inv) ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α := by
  rw [← Category.assoc, ← sequentialLimOneπ_comp_map, Category.assoc,
    sequentialRightDerivedOneIsoLimOne_inv_naturality, ← Category.assoc]

/-- Conjugating the identity cokernel map gives the identity derived-limit map. -/
theorem sequentialRightDerivedOne_conjugate_id (X : ℕᵒᵖ ⥤ C) :
    (sequentialRightDerivedOneIsoLimOne C X).hom ≫ sequentialLimOneMap (𝟙 X) ≫
        (sequentialRightDerivedOneIsoLimOne C X).inv =
      𝟙 (((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj X) := by
  simpa only [sequentialRightDerivedOne_map_eq] using
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map_id X

/-- Conjugating a composite cokernel map preserves composition of derived-limit maps. -/
theorem sequentialRightDerivedOne_conjugate_comp
    {X Y Z : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (sequentialRightDerivedOneIsoLimOne C X).hom ≫ sequentialLimOneMap (α ≫ β) ≫
        (sequentialRightDerivedOneIsoLimOne C Z).inv =
      ((sequentialRightDerivedOneIsoLimOne C X).hom ≫ sequentialLimOneMap α ≫
        (sequentialRightDerivedOneIsoLimOne C Y).inv) ≫
      ((sequentialRightDerivedOneIsoLimOne C Y).hom ≫ sequentialLimOneMap β ≫
        (sequentialRightDerivedOneIsoLimOne C Z).inv) := by
  simpa only [sequentialRightDerivedOne_map_eq] using
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map_comp α β

/-- The comparison restricts to every diagram of inverse sequences. -/
def sequentialRightDerivedOneDiagramIsoLimOne
    {J : Type w} [Category.{w'} J] (A : J ⥤ (ℕᵒᵖ ⥤ C)) :
    A ⋙ (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1 ≅ A ⋙ sequentialLimOneFunctor :=
  isoWhiskerLeft A (sequentialRightDerivedOneNatIsoLimOne C)

end Derived

end CategoryTheory.Limits
