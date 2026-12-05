/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductAxiom
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Tensor and cotensor data of the closed self-enrichment

Let `C` be a symmetric closed monoidal category with Mathlib's scoped self-enrichment, whose
enriched Hom from `X` to `Y` is `(ihom X).obj Y`. This file constructs the literal tensor
adjunction `tensorLeft X ⊣ eCoyoneda C X` and the dual cotensor adjunction
`(internalHom.flip.obj Y).rightOp ⊣ (eHomFunctor C C).flip.obj Y`, whose hom bijection is
currying through the braiding. In a model category satisfying the pushout-product axiom,
tensoring with a cofibrant object preserves cofibrations, and internal-Hom precomposition by a
cofibration into a fibrant object is a fibration (the SM7 corner against the terminal map).

No enriched-Hom localization, derived comparison or weak-Hom outcome is assumed.
-/

@[expose] public section


noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open scoped MonoidalClosed

namespace HomotopicalAlgebra.ClosedSelfEnrichment

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

section Adjunctions

/-- The self-enriched coyoneda functor at `X` is the internal Hom out of `X`. -/
def eCoyonedaIso (X : C) : eCoyoneda C X ≅ ihom X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦
    (Category.comp_id _).trans
      ((enrichedOrdinaryCategorySelf_eHomWhiskerLeft C X g).trans (Category.id_comp _).symm))

/-- The literal tensor adjunction of the self-enrichment. -/
def tensorAdjunction (X : C) : tensorLeft X ⊣ eCoyoneda C X :=
  (ihom.adjunction X).ofNatIsoRight (eCoyonedaIso X).symm

/-- The self-enriched Hom into `Y` is the internal Hom into `Y`. -/
def eHomFlipIso (Y : C) : (eHomFunctor C C).flip.obj Y ≅ internalHom.flip.obj Y :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦
    (Category.comp_id _).trans
      ((enrichedOrdinaryCategorySelf_eHomWhiskerRight C f.unop Y).trans (Category.id_comp _).symm))

variable [SymmetricCategory C]

/-- Currying through the braiding swaps the two variables of an internal Hom. -/
def homSwap (A M Y : C) : (A ⟶ (ihom M).obj Y) ≃ (M ⟶ (ihom A).obj Y) where
  toFun g := curry ((β_ A M).hom ≫ uncurry g)
  invFun h := curry ((β_ M A).hom ≫ uncurry h)
  left_inv g := by simp
  right_inv h := by simp

/-- The dual cotensor adjunction of the self-enrichment: `op (ihom M Y)` is left adjoint to the
internal Hom into `Y`. -/
def cotensorAdjunctionInternal (Y : C) :
    (internalHom.flip.obj Y).rightOp ⊣ internalHom.flip.obj Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M X ↦ (opEquiv _ _).trans (homSwap X.unop M Y)
      homEquiv_naturality_left_symm := by
        intro M' M X f g
        apply Quiver.Hom.unop_inj
        obtain ⟨g', rfl⟩ : ∃ g' : M ⟶ (ihom X.unop).obj Y, g' = g := ⟨g, rfl⟩
        change curry ((β_ M' X.unop).hom ≫ uncurry (f ≫ g')) =
          curry ((β_ M X.unop).hom ≫ uncurry g') ≫ (pre f).app Y
        rw [uncurry_natural_left, curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]
      homEquiv_naturality_right := by
        intro M X X' f g
        obtain ⟨f', rfl⟩ : ∃ f' : X.unop ⟶ (ihom M).obj Y, f'.op = f := ⟨f.unop, rfl⟩
        change curry ((β_ X'.unop M).hom ≫ uncurry (g.unop ≫ f')) =
          curry ((β_ X.unop M).hom ≫ uncurry f') ≫ (pre g.unop).app Y
        rw [uncurry_natural_left, curry_pre_app, BraidedCategory.braiding_naturality_left_assoc] }

/-- The literal cotensor functor of the self-enrichment. -/
abbrev cotensor (Y : C) : C ⥤ Cᵒᵖ :=
  (internalHom.flip.obj Y).rightOp

/-- The literal dual cotensor adjunction against the self-enriched Hom into `Y`. -/
def cotensorAdjunction (Y : C) : cotensor Y ⊣ (eHomFunctor C C).flip.obj Y :=
  (cotensorAdjunctionInternal Y).ofNatIsoRight (eHomFlipIso Y).symm

end Adjunctions

section Model

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  [BraidedCategory C] [ModelCategory C]

/-- Tensoring with a cofibrant object preserves cofibrations. -/
theorem tensor_cofibration (hPP : MonoidalPushoutProductAxiom C) (X : C) [IsCofibrant X]
    {M M' : C} (i : M ⟶ M') (hi : cofibrations C i) :
    cofibrations C ((tensorLeft X).map i) :=
  hPP.whiskerLeft_mem_cofibrations X i hi

omit [BraidedCategory C] in
/-- The SM7 corner against the terminal map: internal-Hom precomposition by a cofibration into a
fibrant object is a fibration. -/
theorem pre_fibration (hPP : MonoidalPushoutProductAxiom C) {M M' : C} (i : M ⟶ M')
    (hi : cofibrations C i) (Y : C) [IsFibrant Y] :
    fibrations C ((pre i).app Y) := by
  rw [← trivialCofibrations_rlp C]
  intro K L j hj
  apply (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (f := i) (g := j) terminalIsTerminal).mp
  exact MorphismProperty.hasLiftingProperty_of_wfs _ _ (hPP.trivial_pushoutProduct_right i j hi hj)
    (mem_fibrations (terminal.from Y))

end Model

end HomotopicalAlgebra.ClosedSelfEnrichment
