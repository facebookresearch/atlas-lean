/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Limits.Types.Products
import MathlibExt.CategoryTheory.Sites.ConnectedComponents

/-! # Components of a product on the walking coreflexive-pair site -/

namespace CategoryTheory.ConnectedComponentsReflexivePairTests

open Limits Opposite
open WalkingReflexivePair.Hom

local notation "W" => WalkingReflexivePair
local notation "z" => WalkingReflexivePair.zero
local notation "o" => WalkingReflexivePair.one
local notation "Spans" => fun a b : W ↦ StructuredArrow (a, b) (Functor.diag W)

private def span {a b c : W} (p : a ⟶ c) (q : b ⟶ c) : Spans a b :=
  StructuredArrow.mk (Y := c) (p, q)

private def axis : (a : W) → (a ⟶ o)
  | z => reflexion
  | o => 𝟙 o

private theorem axis_choice {a : W} (p : a ⟶ z) : ∃ t : o ⟶ z, axis a ≫ t = p := by
  cases p
  · exact ⟨left, rfl⟩
  · exact ⟨right, rfl⟩
  · exact ⟨left, rfl⟩

private theorem axis_move₁ {a b : W} (p : a ⟶ z) (q : b ⟶ z) :
    Nonempty (span (axis a) (q ≫ reflexion) ⟶ span p q) := by
  obtain ⟨t, ht⟩ := axis_choice p
  refine ⟨StructuredArrow.homMk t (Prod.ext ht ?_)⟩
  change (q ≫ reflexion) ≫ t = q
  cases t <;> simp [Category.assoc]

private theorem axis_move₂ {a b : W} (p : a ⟶ z) (q : b ⟶ z) :
    Nonempty (span (p ≫ reflexion) (axis b) ⟶ span p q) := by
  obtain ⟨t, ht⟩ := axis_choice q
  refine ⟨StructuredArrow.homMk t (Prod.ext ?_ ht)⟩
  change (p ≫ reflexion) ≫ t = p
  cases t <;> simp [Category.assoc]

private def toZero : (a : W) → (a ⟶ z)
  | z => 𝟙 z
  | o => left

-- First postcompose to zero. Each leg of a span with vertex zero can then be varied
-- independently by using the common section on the other leg.
private theorem sifted : IsSifted W := by
  let : (Functor.diag W).Final := ⟨by
    rintro ⟨a, b⟩
    let : Nonempty (Spans a b) := ⟨span (toZero a) (toZero b)⟩
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α value eqOfHom s t
    let s₀ := StructuredArrow.mk (s.hom ≫ (Functor.diag W).map (toZero s.right))
    let t₀ := StructuredArrow.mk (t.hom ≫ (Functor.diag W).map (toZero t.right))
    have es : value s = value s₀ := eqOfHom (StructuredArrow.homMk' s (toZero s.right))
    have et : value t = value t₀ := eqOfHom (StructuredArrow.homMk' t (toZero t.right))
    let ps : a ⟶ z := s₀.hom.fst
    let qs : b ⟶ z := s₀.hom.snd
    let pt : a ⟶ z := t₀.hom.fst
    let qt : b ⟶ z := t₀.hom.snd
    change value s = value (span ps qs) at es
    change value t = value (span pt qt) at et
    obtain ⟨h₁⟩ := axis_move₁ ps qs
    obtain ⟨h₂⟩ := axis_move₁ pt qs
    obtain ⟨h₃⟩ := axis_move₂ pt qs
    obtain ⟨h₄⟩ := axis_move₂ pt qt
    exact es.trans ((eqOfHom h₁).symm.trans (eqOfHom h₂)) |>.trans
      ((eqOfHom h₃).symm.trans (eqOfHom h₄)) |>.trans et.symm⟩
  exact ⟨⟩

example : ¬ IsFiltered W := by
  intro h
  obtain ⟨c, t, ht⟩ := h.cocone_maps (left : o ⟶ z) right
  cases t <;> cases ht

private abbrev J : GrothendieckTopology Wᵒᵖ := ⊥
private abbrev atZero : Wᵒᵖᵒᵖ := op (op z)
private abbrev atOne : Wᵒᵖᵒᵖ := op (op o)
private abbrev leftArrow : atOne ⟶ atZero := Quiver.Hom.op (Quiver.Hom.op (left : o ⟶ z))
private abbrev rightArrow : atOne ⟶ atZero := Quiver.Hom.op (Quiver.Hom.op (right : o ⟶ z))

private def diagram : W ⥤ Type :=
  reflexivePair (A := (Bool × Bool) × Bool) (B := Bool × Bool)
    (↾fun p ↦ p.1) (↾fun p ↦ (p.1.1, xor p.1.2 p.2)) (↾fun x ↦ (x, false))
    (by apply ConcreteCategory.hom_ext; intro x; rfl)
    (by
      apply ConcreteCategory.hom_ext
      rintro ⟨tag, bit⟩
      cases bit <;> rfl)

private def F : Sheaf J (Type 0) :=
  ⟨unopUnop W ⋙ diagram, Presheaf.isSheaf_bot _⟩

private def squareDiagram : Wᵒᵖᵒᵖ ⥤ Type where
  obj i := F.obj.obj i × F.obj.obj i
  map f := ↾fun p ↦ (F.obj.map f p.1, F.obj.map f p.2)
  map_id i := by simp only [F.obj.map_id]; rfl
  map_comp f g := by simp only [F.obj.map_comp]; rfl

private def P : Sheaf J (Type 0) := ⟨squareDiagram, Presheaf.isSheaf_bot _⟩
private def first : P ⟶ F := ⟨{ app := fun _ ↦ ↾fun p ↦ p.1, naturality := by intros; rfl }⟩
private def second : P ⟶ F := ⟨{ app := fun _ ↦ ↾fun p ↦ p.2, naturality := by intros; rfl }⟩

private def squareIsProduct : IsLimit (BinaryFan.mk first second) := by
  let pair {T : Sheaf J (Type 0)} (f g : T ⟶ F) : T ⟶ P :=
    ⟨{ app := fun i ↦ ↾fun x ↦ (f.hom.app i x, g.hom.app i x)
       naturality := by
         intro i j k
         apply ConcreteCategory.hom_ext
         intro x
         apply Prod.ext
         · change f.hom.app j (T.obj.map k x) = F.obj.map k (f.hom.app i x)
           exact ConcreteCategory.congr_hom (f.hom.naturality k) x
         · change g.hom.app j (T.obj.map k x) = F.obj.map k (g.hom.app i x)
           exact ConcreteCategory.congr_hom (g.hom.naturality k) x }⟩
  refine BinaryFan.IsLimit.mk _ pair ?_ ?_ ?_
  · intros; apply Sheaf.hom_ext; ext i x; rfl
  · intros; apply Sheaf.hom_ext; ext i x; rfl
  · intro T f g m hf hg
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun h : T ⟶ F ↦ h.hom.app i x) hf)
      (congrArg (fun h : T ⟶ F ↦ h.hom.app i x) hg)

private noncomputable abbrev components := Sheaf.colimUnderlyingPresheaf J

-- This invokes exactly the landed sifted preservation instance, not a filtered instance.
noncomputable example : IsLimit (BinaryFan.mk (components.map first) (components.map second)) := by
  letI : IsSifted W := sifted
  letI : IsSifted Wᵒᵖᵒᵖ := IsSifted.isSifted_of_equiv (opOpEquivalence W)
  letI : PreservesFiniteProducts components :=
    Sheaf.colimUnderlyingPresheaf_preservesFiniteProducts J
  exact mapIsLimitOfPreservesOfIsLimit components _ _ squareIsProduct

private noncomputable def comparison : components.obj P ⟶ components.obj F ⨯ components.obj F :=
  prod.lift (components.map first) (components.map second)

private abbrev a : F.obj.obj atZero := (true, false)
private abbrev a' : F.obj.obj atZero := (true, true)
private abbrev b : F.obj.obj atZero := (false, true)
private abbrev b' : F.obj.obj atZero := (false, false)

-- Each nonidentity change is witnessed by its own element of the common source.
example : a ≠ a' ∧ b ≠ b' := by
  change ((true, false) : Bool × Bool) ≠ (true, true) ∧
    ((false, true) : Bool × Bool) ≠ (false, false)
  decide

private theorem class_eq (x : Bool × Bool) :
    colimit.ι F.obj atZero x = colimit.ι F.obj atZero (x.1, !x.2) := by
  rcases x with ⟨tag, bit⟩
  let witness : F.obj.obj atOne := ((tag, bit), true)
  have hl := ConcreteCategory.congr_hom (colimit.w F.obj leftArrow) witness
  have hr := ConcreteCategory.congr_hom (colimit.w F.obj rightArrow) witness
  cases bit <;> exact hl.trans hr.symm

private theorem pair_class_eq :
    colimit.ι P.obj atZero (a, b) = colimit.ι P.obj atZero (a', b') := by
  let witness : P.obj.obj atOne := ((a, true), (b, true))
  have hl := ConcreteCategory.congr_hom (colimit.w P.obj leftArrow) witness
  have hr := ConcreteCategory.congr_hom (colimit.w P.obj rightArrow) witness
  exact hl.trans hr.symm

example : colimit.ι F.obj atZero a = colimit.ι F.obj atZero a' ∧
    colimit.ι F.obj atZero b = colimit.ι F.obj atZero b' := ⟨class_eq _, class_eq _⟩

-- The two output projections are read through colimit functoriality, independently of
-- product preservation or the equality between representatives in the source.
private theorem comparison_coordinates (x y : F.obj.obj atZero) :
    (comparison ≫ prod.fst) (colimit.ι P.obj atZero (x, y)) = colimit.ι F.obj atZero x ∧
    (comparison ≫ prod.snd) (colimit.ι P.obj atZero (x, y)) = colimit.ι F.obj atZero y := by
  rw [comparison, prod.lift_fst, prod.lift_snd]
  let value : P.obj.obj atZero := (x, y)
  exact ⟨ConcreteCategory.congr_hom (colimit.ι_map first.hom atZero) value,
    ConcreteCategory.congr_hom (colimit.ι_map second.hom atZero) value⟩

example : (comparison ≫ prod.fst) (colimit.ι P.obj atZero (a, b)) = colimit.ι F.obj atZero a' ∧
    (comparison ≫ prod.snd) (colimit.ι P.obj atZero (a, b)) = colimit.ι F.obj atZero b' :=
  ⟨(comparison_coordinates a b).1.trans (class_eq _),
    (comparison_coordinates a b).2.trans (class_eq _)⟩

example : comparison (colimit.ι P.obj atZero (a, b)) =
    comparison (colimit.ι P.obj atZero (a', b')) := congrArg comparison pair_class_eq

end CategoryTheory.ConnectedComponentsReflexivePairTests
