/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.NativeAttachCellsFixedLabels
import MathlibExt.AlgebraicTopology.ModelCategory.CompletedAttachmentCorner
import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonDiagram
import MathlibExt.AlgebraicTopology.ModelCategory.OriginalCellCofibrationHistory

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v w wK

noncomputable section

example {C : Type u} [Category.{v} C] {K : Type wK} {A B : K → C}
    {g : ∀ k, A k ⟶ B k} {X Y : C} {p : X ⟶ Y}
    (c : AttachCells.{w} g p) (i : c.ι) :
    (NativeAttachCellsFixedLabels.fixedAttachment c).cellAt (c.π i) ⟨i, rfl⟩ = c.cell i :=
  NativeAttachCellsFixedLabels.original_cell c i

open CompletedAttachmentCorner in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {A B E Y D : C} (a : A ⟶ E) (b : A ⟶ B)
    (c : E ⟶ Y) (d : B ⟶ Y) (h : a ≫ c = b ≫ d) (t : E ⟶ D) :
    (pushout.inl b (a ≫ t) ≫ step a b c d h t = d ≫ pushout.inl c t) ∧
      (pushout.inr b (a ≫ t) ≫ step a b c d h t = pushout.inr c t) :=
  ⟨step_inl a b c d h t, step_inr a b c d h t⟩

open CompletedComparisonDiagram in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {J : Type w} [Category.{wK} J] {F G : J ⥤ C} (α : F ⟶ G) (d : Cocone F)
    {i j : J} (f : i ⟶ j) :
    pushout.inr (α.app i) (d.ι.app i) ≫ (diagram α d).map f =
      pushout.inr (α.app j) (d.ι.app j) := map_inr α d f

example {C : Type u} [Category.{v} C] [ModelCategory C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    (d : CofibrantGenerationData C κ)
    {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
    {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f) (j : O) :
    (OriginalCellCofibrationHistory.history d c).F = c.F ∧ cofibrations C (c.incl.app j) :=
  ⟨rfl, OriginalCellCofibrationHistory.inclusion_cofibration d c j⟩

open CompletedAttachmentCorner in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {A B E Y D : C} (a : A ⟶ E) (b : A ⟶ B)
    (c : E ⟶ Y) (d : B ⟶ Y) (h : a ≫ c = b ≫ d) (t : E ⟶ D) :
    IsPushout (corner a b c d h) (oldToFront a b t) (pushout.inl c t) (step a b c d h t) :=
  isPushout a b c d h t

open CompletedComparisonDiagram in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {J : Type w} [Category.{wK} J] {F G : J ⥤ C} (α : F ⟶ G) (d a : Cocone F)
    (ha : IsColimit a) (b : Cocone G) (hb : IsColimit b) (i₀ : J) (root : ∀ j, i₀ ⟶ j)
    (s : Cocone (diagram α d)) (j : J) :
    (cocone α d a ha b).ι.app j ≫ (isColimit α d a ha b hb i₀ root).desc s = s.ι.app j :=
  (isColimit α d a ha b hb i₀ root).fac s j

open CompletedComparisonDiagram in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {J : Type w} [Category.{wK} J] {F G : J ⥤ C} (α : F ⟶ G) (a : Cocone F)
    (ha : IsColimit a) (b : Cocone G) :
    (selfPointIso α a ha b).inv = pushout.inl (comparison α a ha b) (completion a a ha) :=
  selfPointIso_inv α a ha b
