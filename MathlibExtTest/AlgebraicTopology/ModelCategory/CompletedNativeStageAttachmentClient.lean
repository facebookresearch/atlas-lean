/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.CompletedNativeStageAttachment

/-! # The completed successor reads back its exact complementary raw occurrence -/

set_option autoImplicit false
noncomputable section

universe u v w wK uJ vJ

open CategoryTheory Limits HomotopicalAlgebra
open CompletedNativeStageAttachment

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  [HasCoproducts.{w} C] {K : Type wK} [Small.{w} K]
  {A B : K → C} (g : ∀ k, A k ⟶ B k)
  {J : Type uJ} [Category.{vJ} J] {F G : J ⥤ C} (α : F ⟶ G) (d : Cocone F)
  {i j : J} (f : i ⟶ j)
  (old : AttachCells.{w} g (F.map f)) (large : AttachCells.{w} g (G.map f))
  (e : old.ι ↪ large.ι) (hLabel : ∀ k, old.π k = large.π (e k))
  (hBoundary : ∀ k, (old.cofan₁.inj k ≫ old.g₁) ≫ α.app i =
    eqToHom (congrArg A (hLabel k)) ≫ (large.cofan₁.inj (e k) ≫ large.g₁))
  (hCell : ∀ k, old.cell k ≫ α.app j =
    eqToHom (congrArg B (hLabel k)) ≫ large.cell (e k))

example (k : (attachment g α d f old large e hLabel hBoundary hCell).ι) :
    let raw := rawEmbedding g α d f old large e hLabel hBoundary hCell k
    (¬ ∃ a : old.ι, e a = raw) ∧
      large.π raw = (attachment g α d f old large e hLabel hBoundary hCell).π k ∧
      (attachment g α d f old large e hLabel hBoundary hCell).cell k =
        eqToHom (congrArg B (label_raw g α d f old large e hLabel hBoundary hCell k).symm) ≫
          large.cell raw ≫ pushout.inl (α.app j) (d.ι.app j) :=
  ⟨raw_not_selected g α d f old large e hLabel hBoundary hCell k,
    label_raw g α d f old large e hLabel hBoundary hCell k,
    cell_raw g α d f old large e hLabel hBoundary hCell k⟩
