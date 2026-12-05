/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Adjunction.PushoutPullbackFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Consumers of chosen pushout/pullback transposition

The abstract consumer has independent object and morphism universes and no global limit or
modal hypotheses. A concrete consumer assembles the caller's sum and product objects through
Mathlib's pointwise constructors. It checks both complete Hom functions, their maps, unit and
counit, and transport to distinct `ULift` choices.
-/

noncomputable section

open CategoryTheory Limits
open CategoryTheory.Adjunction.PushoutPullback

universe v₁ v₂ u₁ u₂ w

namespace MathlibExtTest.CategoryTheory.Adjunction.PushoutPullback

section IndependentUniverses

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L₀ L₁ L₂ P : C ⥤ D} {R₀ R₁ R₂ Q : D ⥤ C}
  {α₁ : L₀ ⟶ L₁} {α₂ : L₀ ⟶ L₂} {β₁ : R₁ ⟶ R₀} {β₂ : R₂ ⟶ R₀}
  (s : Compatibility α₁ α₂ β₁ β₂)
  {ι₁ : L₁ ⟶ P} {ι₂ : L₂ ⟶ P} {π₁ : Q ⟶ R₁} {π₂ : Q ⟶ R₂}
  (hP : ∀ X, IsPushout (α₁.app X) (α₂.app X) (ι₁.app X) (ι₂.app X))
  (hQ : ∀ Y, IsPullback (π₁.app Y) (π₂.app Y) (β₁.app Y) (β₂.app Y))

-- These are the two additional naturality directions supplied by the standard core API.
example {X X' : C} {Y : D} (f : X ⟶ X') (h : P.obj X' ⟶ Y) :
    s.homEquiv hP hQ X Y (P.map f ≫ h) = f ≫ s.homEquiv hP hQ X' Y h :=
  (s.coreHomEquiv hP hQ).homEquiv_naturality_left f h

example {X : C} {Y Y' : D} (k : X ⟶ Q.obj Y) (g : Y ⟶ Y') :
    (s.homEquiv hP hQ X Y').symm (k ≫ Q.map g) =
      (s.homEquiv hP hQ X Y).symm k ≫ g :=
  (s.coreHomEquiv hP hQ).homEquiv_naturality_right_symm k g

example (X : C) (Y : D) :
    P.map ((s.adjunction hP hQ).unit.app X) ≫
        (s.adjunction hP hQ).counit.app (P.obj X) = 𝟙 (P.obj X) ∧
      (s.adjunction hP hQ).unit.app (Q.obj Y) ≫
        Q.map ((s.adjunction hP hQ).counit.app Y) = 𝟙 (Q.obj Y) :=
  ⟨(s.adjunction hP hQ).left_triangle_components X,
    (s.adjunction hP hQ).right_triangle_components Y⟩

-- Actual primitive adjunctions still require the displayed conjugate-mate equations.
example (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (h₁ : β₁ = conjugateEquiv a₁ a₀ α₁) (h₂ : β₂ = conjugateEquiv a₂ a₀ α₂) : P ⊣ Q :=
  (Compatibility.ofAdjunctions a₀ a₁ a₂ α₁ α₂ β₁ β₂ h₁ h₂).adjunction hP hQ

end IndependentUniverses

namespace SumProduct

abbrev emptyFunctor : Type w ⥤ Type w := (Functor.const _).obj (PEmpty : Type w)
abbrev unitFunctor : Type w ⥤ Type w := (Functor.const _).obj (PUnit : Type w)

def fromEmpty : emptyFunctor.{w} ⟶ 𝟭 (Type w) where
  app X := Types.isInitialPEmpty.to X
  naturality _ _ _ := Types.isInitialPEmpty.hom_ext _ _

def toUnit : 𝟭 (Type w) ⟶ unitFunctor.{w} where
  app X := Types.isTerminalPUnit.from X
  naturality _ _ _ := Types.isTerminalPUnit.hom_ext _ _

def identityCore : Adjunction.CoreHomEquiv (𝟭 (Type w)) (𝟭 (Type w)) where
  homEquiv _ _ := Equiv.refl _
  homEquiv_naturality_left_symm _ _ := rfl
  homEquiv_naturality_right _ _ := rfl

-- The central primitive transpose is deliberately only an objectwise embedding.
def compatibility : Compatibility fromEmpty.{w} fromEmpty toUnit toUnit where
  trans₀ X _ :=
    { toFun _ := Types.isTerminalPUnit.from X
      inj' _ _ _ := Types.isInitialPEmpty.hom_ext _ _ }
  equiv₁ := identityCore
  equiv₂ := identityCore
  mate₁ _ _ _ := Types.isTerminalPUnit.hom_ext _ _
  mate₂ _ _ _ := Types.isTerminalPUnit.hom_ext _ _

theorem spanSquare (X : Type w) :
    IsPushout (fromEmpty.app X) (fromEmpty.app X) (↾Sum.inl) (↾Sum.inr) :=
  (IsPushout.of_isColimit_binaryCofan_of_isInitial
    (Types.binaryCoproductColimit X X) Types.isInitialPEmpty).flip

theorem cospanSquare (Y : Type w) :
    IsPullback (↾(_root_.Prod.fst : Y × Y → Y)) (↾(_root_.Prod.snd : Y × Y → Y))
      (toUnit.app Y) (toUnit.app Y) :=
  IsPullback.of_is_product (Types.binaryProductLimit Y Y) Types.isTerminalPUnit

def chosenSpan (X : Type w) : ColimitCocone ((span fromEmpty fromEmpty).flip.obj X) := by
  let e := diagramIsoSpan ((span fromEmpty fromEmpty).flip.obj X)
  exact ⟨(Cocone.precompose e.hom).obj (spanSquare X).cocone,
    (IsColimit.precomposeHomEquiv e _).symm (spanSquare X).isColimit⟩

def pushoutCocone : Cocone (span fromEmpty.{w} fromEmpty) :=
  combineCocones _ chosenSpan

def pullbackCone : PullbackCone toUnit.{w} toUnit :=
  PullbackCone.combine _ _ (fun Y ↦ (cospanSquare Y).cone)
    (fun Y ↦ (cospanSquare Y).isLimit)

abbrev sumFunctor : Type w ⥤ Type w := pushoutCocone.{w}.pt
abbrev productFunctor : Type w ⥤ Type w := pullbackCone.{w}.pt
abbrev inl : 𝟭 (Type w) ⟶ sumFunctor.{w} := pushoutCocone.ι.app WalkingSpan.left
abbrev inr : 𝟭 (Type w) ⟶ sumFunctor.{w} := pushoutCocone.ι.app WalkingSpan.right
abbrev fst : productFunctor.{w} ⟶ 𝟭 (Type w) := pullbackCone.fst
abbrev snd : productFunctor.{w} ⟶ 𝟭 (Type w) := pullbackCone.snd

theorem functorSpanSquare (X : Type w) :
    IsPushout (fromEmpty.app X) (fromEmpty.app X) (inl.app X) (inr.app X) :=
  spanSquare X

theorem functorCospanSquare (Y : Type w) :
    IsPullback (fst.app Y) (snd.app Y) (toUnit.app Y) (toUnit.app Y) :=
  cospanSquare Y

def adjunction : sumFunctor.{w} ⊣ productFunctor.{w} :=
  compatibility.adjunction functorSpanSquare functorCospanSquare

-- The assembled functors retain the exact chosen objects, not replacement limits.
example (X : Type w) : sumFunctor.obj X = (X ⊕ X) := rfl
example (Y : Type w) : productFunctor.obj Y = (Y × Y) := rfl

theorem map_sum {X X' : Type w} (f : X ⟶ X') :
    sumFunctor.map f = ↾(Sum.map f f) := by
  apply (functorSpanSquare X).hom_ext
  · change inl.app X ≫ sumFunctor.map f = f ≫ inl.app X'
    exact (inl.naturality f).symm
  · change inr.app X ≫ sumFunctor.map f = f ≫ inr.app X'
    exact (inr.naturality f).symm

theorem map_product {Y Y' : Type w} (g : Y ⟶ Y') :
    productFunctor.map g = ↾(fun p ↦ (g p.1, g p.2)) := by
  apply (functorCospanSquare Y').hom_ext
  · change productFunctor.map g ≫ fst.app Y' = fst.app Y ≫ g
    exact fst.naturality g
  · change productFunctor.map g ≫ snd.app Y' = snd.app Y ≫ g
    exact snd.naturality g

theorem forward (X Y : Type w) (h : sumFunctor.obj X ⟶ Y) :
    adjunction.homEquiv X Y h = ↾(fun x ↦ (h (Sum.inl x), h (Sum.inr x))) := by
  rw [adjunction, Compatibility.adjunction_homEquiv]
  apply (functorCospanSquare Y).hom_ext
  · rw [Compatibility.homEquiv_fst]
    rfl
  · rw [Compatibility.homEquiv_snd]
    rfl

theorem inverse (X Y : Type w) (k : X ⟶ productFunctor.obj Y) :
    (adjunction.homEquiv X Y).symm k =
      ↾(Sum.elim (fun x ↦ (k x).1) (fun x ↦ (k x).2)) := by
  rw [adjunction, Compatibility.adjunction_homEquiv]
  apply (functorSpanSquare X).hom_ext
  · rw [Compatibility.inl_homEquiv_symm]
    rfl
  · rw [Compatibility.inr_homEquiv_symm]
    rfl

theorem unit (X : Type w) :
    adjunction.unit.app X = ↾(fun x : X ↦ ((Sum.inl x : X ⊕ X), (Sum.inr x : X ⊕ X))) := by
  apply (functorCospanSquare (sumFunctor.obj X)).hom_ext
  · rw [adjunction, Compatibility.unit_fst]
    rfl
  · rw [adjunction, Compatibility.unit_snd]
    rfl

theorem counit (Y : Type w) :
    adjunction.counit.app Y = ↾(Sum.elim _root_.Prod.fst _root_.Prod.snd) := by
  apply (functorSpanSquare (productFunctor.obj Y)).hom_ext
  · rw [adjunction, Compatibility.inl_counit]
    rfl
  · rw [adjunction, Compatibility.inr_counit]
    rfl

-- Distinct leg values detect reversing the two primitive transposes or the two projections.
example :
    adjunction.homEquiv Bool ℕ
      (↾(Sum.elim (fun b ↦ cond b 1 0) (fun b ↦ cond b 3 2))) false = (0, 2) := by
  rw [forward]
  rfl

example : adjunction.counit.app ℕ (Sum.inl ((7, 9) : ℕ × ℕ)) = (7 : ℕ) := by
  rw [counit]
  rfl
example : adjunction.counit.app ℕ (Sum.inr ((7, 9) : ℕ × ℕ)) = (9 : ℕ) := by
  rw [counit]
  rfl

-- The assembly supplies the actual identity and composition laws for both functors.
example (X : Type w) : sumFunctor.map (𝟙 X) = 𝟙 (X ⊕ X) := sumFunctor.map_id X
example (Y : Type w) : productFunctor.map (𝟙 Y) = 𝟙 (Y × Y) := productFunctor.map_id Y
example {X X' X'' : Type w} (f : X ⟶ X') (g : X' ⟶ X'') :
    sumFunctor.map (f ≫ g) = sumFunctor.map f ≫ sumFunctor.map g :=
  sumFunctor.map_comp f g
example {Y Y' Y'' : Type w} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    productFunctor.map (f ≫ g) = productFunctor.map f ≫ productFunctor.map g :=
  productFunctor.map_comp f g

def liftIso (A : Type w) : A ≅ ULift.{w} A :=
  (Equiv.ulift : ULift.{w} A ≃ A).symm.toIso

theorem liftedSpanSquare (X : Type w) :
    IsPushout (fromEmpty.app X) (fromEmpty.app X)
      (↾(fun x ↦ (ULift.up (Sum.inl x) : ULift.{w} (X ⊕ X))))
      (↾(fun x ↦ (ULift.up (Sum.inr x) : ULift.{w} (X ⊕ X)))) :=
  (spanSquare X).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (liftIso (X ⊕ X))
    (by rfl) (by rfl) (by rfl) (by rfl)

theorem liftedCospanSquare (Y : Type w) :
    IsPullback (↾(fun p : ULift.{w} (Y × Y) ↦ p.down.1))
      (↾(fun p : ULift.{w} (Y × Y) ↦ p.down.2)) (toUnit.app Y) (toUnit.app Y) :=
  (cospanSquare Y).of_iso (liftIso (Y × Y)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rfl) (by rfl) (by rfl) (by rfl)

-- The entire forward and inverse functions compare two genuinely different chosen vertices.
example (X Y : Type w) (h : ULift.{w} (X ⊕ X) ⟶ Y) :
    (compatibility.objectwise X Y).homEquiv (liftedSpanSquare X) (liftedCospanSquare Y) h =
      (compatibility.objectwise X Y).homEquiv (spanSquare X) (cospanSquare Y)
        (↾ULift.up ≫ h) ≫ ↾ULift.up :=
  HomCompatibility.homEquiv_change_choice (compatibility.objectwise X Y)
    (spanSquare X) (cospanSquare Y) (liftedSpanSquare X) (liftedCospanSquare Y)
    (liftIso (X ⊕ X)).hom (liftIso (Y × Y)).hom
    rfl rfl rfl rfl h

example (X Y : Type w) (k : X ⟶ Y × Y) :
    ↾ULift.up ≫ ((compatibility.objectwise X Y).homEquiv
        (liftedSpanSquare X) (liftedCospanSquare Y)).symm (k ≫ ↾ULift.up) =
      ((compatibility.objectwise X Y).homEquiv (spanSquare X) (cospanSquare Y)).symm k :=
  HomCompatibility.homEquiv_symm_change_choice (compatibility.objectwise X Y)
    (spanSquare X) (cospanSquare Y) (liftedSpanSquare X) (liftedCospanSquare Y)
    (liftIso (X ⊕ X)).hom (liftIso (Y × Y)).hom
    rfl rfl rfl rfl k

namespace NonSurjective

def comparison : ℕ ⟶ Bool := ↾(fun _ : ℕ ↦ false)

-- The central transpose omits every nonconstant or true-valued function Bool → Bool.
def compatibility : HomCompatibility (fromEmpty.app Bool) (fromEmpty.app Bool)
    comparison comparison Bool ℕ where
  trans₀ :=
    { toFun _ := ↾(fun _ : Bool ↦ false)
      inj' _ _ _ := Types.isInitialPEmpty.hom_ext _ _ }
  equiv₁ := Equiv.refl _
  equiv₂ := Equiv.refl _
  mate₁ _ := by ext x; rfl
  mate₂ _ := by ext x; rfl

theorem not_surjective : ¬ Function.Surjective compatibility.trans₀ := by
  intro h
  obtain ⟨k, hk⟩ := h (↾(fun _ : Bool ↦ true))
  exact Bool.false_ne_true (ConcreteCategory.congr_hom hk false)

theorem square :
    IsPullback (↾(_root_.Prod.fst : ℕ × ℕ → ℕ)) (↾(_root_.Prod.snd : ℕ × ℕ → ℕ))
      comparison comparison := by
  refine IsPullback.mk' (by ext p; rfl) ?_ ?_
  · intro T φ φ' hfst hsnd
    ext x
    · simpa only [types_comp_apply, TypeCat.ofHom_apply, TypeCat.Fun.toFun_apply] using
        types_congr_hom hfst x
    · simpa only [types_comp_apply, TypeCat.ofHom_apply, TypeCat.Fun.toFun_apply] using
        types_congr_hom hsnd x
  · intro T a b _
    exact ⟨↾(fun x ↦ (a x, b x)), rfl, rfl⟩

-- The complete equivalence still works on nontrivial Hom sets with this nonsurjective input.
example (h : Bool ⊕ Bool ⟶ ℕ) :
    compatibility.homEquiv (spanSquare Bool) square h =
      ↾(fun x : Bool ↦ (h (Sum.inl x), h (Sum.inr x))) := by
  apply square.hom_ext
  · rw [HomCompatibility.homEquiv_fst]
    rfl
  · rw [HomCompatibility.homEquiv_snd]
    rfl

#print axioms not_surjective

end NonSurjective

#print axioms adjunction
#print axioms forward
#print axioms inverse

end SumProduct

end MathlibExtTest.CategoryTheory.Adjunction.PushoutPullback
