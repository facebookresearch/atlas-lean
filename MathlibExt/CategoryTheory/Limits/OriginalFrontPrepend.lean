/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex

module

public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
public import Mathlib.Order.SuccPred.WithBot

/-!
# Prepend the actual front to a continuous suffix

A single new bottom vertex represents the raw front. The suffix keeps
its original vertices, transitions, limit presentations, and endpoint
cocone. The new first step is the raw front followed by the suffix's
actual bottom identification.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w v u
open CategoryTheory Limits

namespace CategoryTheory.TransfiniteCompositionOfShape.FrontPrepend

variable {J : Type w} [LinearOrder J] [OrderBot J]
  {C : Type u} [Category.{v} C] {X : C}
  (F : J ⥤ C) (u : X ⟶ F.obj ⊥)

def stage : WithBot J → C
  | none => X
  | some j => F.obj j

def transition : ∀ {i j : WithBot J}, (i ⟶ j) →
    (stage (C := C) (X := X) F i ⟶ stage (C := C) (X := X) F j)
  | none, none, _ => 𝟙 _
  | none, some j, _ => u ≫ F.map (homOfLE (bot_le : (⊥ : J) ≤ j))
  | some i, none, g => (WithBot.not_coe_le_bot i (leOfHom g)).elim
  | some i, some j, g => F.map (homOfLE (WithBot.coe_le_coe.mp (leOfHom g)) : i ⟶ j)

/-- The ambient stage diagram adds just the actual raw front object. -/
def diagram : WithBot J ⥤ C where
  obj := stage (C := C) (X := X) F
  map := transition F u
  map_id i := by
    cases i with
    | bot => rfl
    | coe i =>
      change F.map (homOfLE (le_refl i)) = 𝟙 (F.obj i)
      exact (congrArg F.map (Subsingleton.elim _ (𝟙 i))).trans (F.map_id i)
  map_comp {i j k} a b := by
    cases i with
    | bot =>
      cases j with
      | bot =>
        cases k
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
      | coe j =>
        cases k with
        | bot => exact (WithBot.not_coe_le_bot j (leOfHom b)).elim
        | coe k =>
          change u ≫ F.map (homOfLE bot_le : (⊥ : J) ⟶ k) =
            (u ≫ F.map (homOfLE bot_le : (⊥ : J) ⟶ j)) ≫
              F.map (homOfLE (WithBot.coe_le_coe.mp (leOfHom b)))
          rw [Category.assoc, ← F.map_comp]
          exact congrArg (fun h : (⊥ : J) ⟶ k => u ≫ F.map h) (Subsingleton.elim _ _)
    | coe i =>
      cases j with
      | bot => exact (WithBot.not_coe_le_bot i (leOfHom a)).elim
      | coe j =>
        cases k with
        | bot => exact (WithBot.not_coe_le_bot j (leOfHom b)).elim
        | coe k =>
          exact (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)

variable {F} {u}

def includeSuffix : J →o WithBot J where
  toFun j := j
  monotone' _ _ h := WithBot.coe_le_coe.mpr h

theorem includeSuffix_final : (includeSuffix (J := J)).monotone.functor.Final := by
  rw [Monotone.final_functor_iff]
  intro j
  cases j with
  | bot => exact ⟨⊥, bot_le⟩
  | coe j => exact ⟨j, le_rfl⟩

variable [SuccOrder J]

private theorem limit_suffix {j : J} (hj : Order.IsSuccLimit (j : WithBot J)) :
    Order.IsSuccLimit j := by
  have h₀ : (⊥ : J) < j := by
    have h := hj.succ_lt (WithBot.bot_lt_coe j)
    rw [WithBot.orderSucc_bot] at h
    exact WithBot.coe_lt_coe.mp h
  refine ⟨fun h => h₀.not_ge (h bot_le), Order.isSuccPrelimit_of_succ_lt ?_⟩
  intro k hk
  have h := hj.succ_lt (WithBot.coe_lt_coe.mpr hk)
  rw [WithBot.orderSucc_coe] at h
  exact WithBot.coe_lt_coe.mp h

def includePrefix (j : J) : Set.Iio j →o Set.Iio (j : WithBot J) where
  toFun k := ⟨k.1, WithBot.coe_lt_coe.mpr k.2⟩
  monotone' _ _ h := WithBot.coe_le_coe.mpr h

omit [SuccOrder J] in
private theorem includePrefix_final (j : J) (h : (⊥ : J) < j) :
    (includePrefix j).monotone.functor.Final := by
  rw [Monotone.final_functor_iff]
  rintro ⟨k, hk⟩
  cases k with
  | bot => exact ⟨⟨⊥, h⟩, (bot_le : (⊥ : WithBot J) ≤ ((⊥ : J) : WithBot J))⟩
  | coe k => exact ⟨⟨k, WithBot.coe_lt_coe.mp hk⟩, le_rfl⟩

/-- Adding the raw front preserves every original suffix limit. -/
theorem diagram_continuous [F.IsWellOrderContinuous] :
    (diagram F u).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    cases m with
    | bot => exact (Order.not_isSuccLimit_bot hm).elim
    | coe j =>
      have h := limit_suffix hm
      have hb : (⊥ : J) < j := lt_of_le_of_ne bot_le (Ne.symm h.ne_bot)
      let _ : (includePrefix j).monotone.functor.Final := includePrefix_final j hb
      refine ⟨(Functor.Final.isColimitWhiskerEquiv (includePrefix j).monotone.functor _).1 ?_⟩
      change IsColimit ((Set.principalSegIio j).cocone F)
      exact F.isColimitOfIsWellOrderContinuous j h

variable {Y : C}

/-- The complete endpoint cocone uses the original suffix maps at every old vertex. -/
def appendCocone (c : Cocone F) : Cocone (diagram F u) where
  pt := c.pt
  ι :=
    { app := fun (i : WithBot J) => match i with
        | none => u ≫ c.ι.app ⊥
        | some j => c.ι.app j
      naturality := by
        intro i j f
        cases i with
        | bot =>
          cases j with
          | bot => exact (Category.id_comp _).trans (Category.comp_id _).symm
          | coe j =>
            change (u ≫ F.map (homOfLE bot_le : (⊥ : J) ⟶ j)) ≫ c.ι.app j =
              (u ≫ c.ι.app ⊥) ≫ 𝟙 c.pt
            exact (Category.assoc _ _ _).trans
              ((congrArg (fun m => u ≫ m) (c.w (homOfLE bot_le : (⊥ : J) ⟶ j))).trans
                (Category.comp_id _).symm)
        | coe i =>
          cases j with
          | bot => exact (WithBot.not_coe_le_bot i (leOfHom f)).elim
          | coe j => exact c.ι.naturality (homOfLE (WithBot.coe_le_coe.mp (leOfHom f))) }

/-- The unchanged endpoint satisfies the full extended colimit property. -/
def appendIsColimit (c : Cocone F) (hc : IsColimit c) :
    IsColimit (appendCocone (u := u) c) := by
  let _ : (includeSuffix (J := J)).monotone.functor.Final := includeSuffix_final
  apply (Functor.Final.isColimitWhiskerEquiv (includeSuffix (J := J)).monotone.functor _).1
  exact hc

variable [WellFoundedLT J] {Z : C} {g : Y ⟶ Z}
  (c : TransfiniteCompositionOfShape J g) (f : X ⟶ Y)

/-- Prepending the raw front preserves the original suffix and final endpoint. -/
def append : TransfiniteCompositionOfShape (WithBot J) (f ≫ g) where
  F := diagram c.F (f ≫ c.isoBot.inv)
  isoBot := Iso.refl _
  isWellOrderContinuous := diagram_continuous
  incl := (appendCocone (u := f ≫ c.isoBot.inv) (Cocone.mk Z c.incl)).ι
  isColimit := appendIsColimit _ c.isColimit
  fac := by
    change 𝟙 X ≫ ((f ≫ c.isoBot.inv) ≫ c.incl.app ⊥) = f ≫ g
    rw [Category.id_comp, Category.assoc, c.fac]

/-- The new first step is the original raw front into the literal suffix bottom. -/
theorem append_first :
    (append c f).F.map (homOfLE (Order.le_succ (⊥ : WithBot J))) = f ≫ c.isoBot.inv := by
  change (f ≫ c.isoBot.inv) ≫ c.F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊥)) = f ≫ c.isoBot.inv
  rw [Subsingleton.elim (homOfLE (bot_le : (⊥ : J) ≤ ⊥)) (𝟙 (⊥ : J)),
    c.F.map_id, Category.comp_id]

/-- Every original suffix step keeps its exact map and both endpoints. -/
theorem append_suffix (j : J) :
    (append c f).F.map (homOfLE (Order.le_succ (j : WithBot J))) =
      c.F.map (homOfLE (Order.le_succ j)) :=
  congrArg c.F.map (Subsingleton.elim _ _)

/-- Any original suffix transition keeps its actual map. -/
theorem append_map {i j : J} (p : i ⟶ j) :
    (append c f).F.map (WithBot.coe_mono.functor.map p) = c.F.map p :=
  congrArg c.F.map (Subsingleton.elim _ _)

/-- Every suffix endpoint leg is exactly the old one. -/
theorem append_incl (j : J) : (append c f).incl.app (j : WithBot J) = c.incl.app j :=
  rfl

end CategoryTheory.TransfiniteCompositionOfShape.FrontPrepend
