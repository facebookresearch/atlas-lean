/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.Order.SuccPred.Limit

/-!
# Lifting across a monomorphism from the original relative cells

A lift of the original root together with lifts of the actual individual cell maps
produces a lift from the original endpoint. The construction retains the original
successor pushouts and the colimit cocones at limit stages and at the endpoint.
-/

@[expose] public section

set_option autoImplicit false

universe w w' t u v

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace HomotopicalAlgebra.RelativeCellComplex

variable {C : Type u} [Category.{v} C]
  {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {α : O → Type t} {A B : (j : O) → α j → C}
  {basicCell : (j : O) → (k : α j) → A j k ⟶ B j k}
  {X Y Z T : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} basicCell f) (q : Y ⟶ T) (p : Z ⟶ T) [Mono p]
  (r : X ⟶ Z) (hr : r ≫ p = f ≫ q)
  (b : (a : c.Cells) → B a.j a.i ⟶ Z)
  (hb : ∀ a : c.Cells, b a ≫ p = a.ι ≫ q)

include r hr b hb in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
private theorem stageLiftExists (j : O) :
    ∃ m : c.F.obj j ⟶ Z, m ≫ p = c.incl.app j ≫ q := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    refine ⟨c.isoBot.hom ≫ r, ?_⟩
    have hroot : c.isoBot.hom ≫ f = c.incl.app ⊥ := by
      calc
        c.isoBot.hom ≫ f = c.isoBot.hom ≫ (c.isoBot.inv ≫ c.incl.app ⊥) :=
          congrArg (fun z => c.isoBot.hom ≫ z) c.fac.symm
        _ = c.incl.app ⊥ := c.isoBot.hom_inv_id_assoc _
    rw [Category.assoc, hr, ← Category.assoc]
    exact congrArg (fun z => z ≫ q) hroot
  | succ j hj ih =>
    obtain ⟨m, hm⟩ := ih
    let a := c.attachCells j hj
    let s : Cofan (fun k : a.ι => B j (a.π k)) :=
      Cofan.mk Z (fun k => b ⟨j, hj, k⟩)
    let n : a.cofan₂.pt ⟶ Z := a.isColimit₂.desc s
    have hn (k : a.ι) : a.cofan₂.inj k ≫ n = b ⟨j, hj, k⟩ :=
      a.isColimit₂.fac s ⟨k⟩
    have hnp : n ≫ p = a.g₂ ≫ c.incl.app (Order.succ j) ≫ q := by
      apply Cofan.IsColimit.hom_ext a.isColimit₂
      intro k
      rw [← Category.assoc, hn]
      have hcell := hb ⟨j, hj, k⟩
      change b ⟨j, hj, k⟩ ≫ p =
        ((a.cofan₂.inj k ≫ a.g₂) ≫ c.incl.app (Order.succ j)) ≫ q at hcell
      simpa only [Cells.i, Category.assoc] using hcell
    have hmn : a.g₁ ≫ m = a.m ≫ n := by
      apply (cancel_mono p).1
      simp only [Category.assoc, hm, hnp]
      rw [← (Cocone.mk Y c.incl).w (homOfLE (Order.le_succ j))]
      simp only [← Category.assoc]
      rw [a.isPushout.w]
    refine ⟨a.isPushout.desc m n hmn, ?_⟩
    apply a.isPushout.hom_ext
    · rw [← Category.assoc, a.isPushout.inl_desc]
      rw [← Category.assoc, (Cocone.mk Y c.incl).w]
      exact hm
    · rw [← Category.assoc, a.isPushout.inr_desc]
      exact hnp
  | isSuccLimit j hj ih =>
    let m (k : Set.Iio j) : c.F.obj k.1 ⟶ Z := (ih k.1 k.2).choose
    have hm (k : Set.Iio j) : m k ≫ p = c.incl.app k.1 ≫ q :=
      (ih k.1 k.2).choose_spec
    let s : Cocone ((Set.principalSegIio j).monotone.functor ⋙ c.F) :=
      { pt := Z
        ι :=
          { app := m
            naturality := fun k l g => by
              change (c.F.map ((Set.principalSegIio j).monotone.functor.map g)) ≫ m l =
                m k ≫ 𝟙 Z
              rw [Category.comp_id]
              apply (cancel_mono p).1
              simp only [Category.assoc, hm]
              change c.F.map (homOfLE (leOfHom g) : k.1 ⟶ l.1) ≫
                c.incl.app l.1 ≫ q = c.incl.app k.1 ≫ q
              simpa only [Category.assoc] using congrArg (fun z => z ≫ q)
                ((Cocone.mk Y c.incl).w
                  (homOfLE (leOfHom g) : k.1 ⟶ l.1)) } }
    let hc := c.F.isColimitOfIsWellOrderContinuous j hj
    refine ⟨hc.desc s, ?_⟩
    apply hc.hom_ext
    intro k
    rw [← Category.assoc, hc.fac]
    exact (hm k).trans (by
      change c.incl.app k.1 ≫ q =
        c.F.map (homOfLE k.2.le) ≫ c.incl.app j ≫ q
      rw [← Category.assoc, (Cocone.mk Y c.incl).w])

include c r hr b hb in
/-- A map through a monomorphism is constructed from its actual root and all
original cell maps, using the original successor pushouts and limit cocones. -/
theorem exists_lift_through_mono : ∃ m : Y ⟶ Z, m ≫ p = q := by
  let m (j : O) : c.F.obj j ⟶ Z := (stageLiftExists c q p r hr b hb j).choose
  have hm (j : O) : m j ≫ p = c.incl.app j ≫ q :=
    (stageLiftExists c q p r hr b hb j).choose_spec
  let s : Cocone c.F :=
    { pt := Z
      ι :=
        { app := m
          naturality := fun j k g => by
            change c.F.map g ≫ m k = m j ≫ 𝟙 Z
            rw [Category.comp_id]
            apply (cancel_mono p).1
            simp only [Category.assoc, hm]
            simpa only [Category.assoc] using
              congrArg (fun z => z ≫ q) ((Cocone.mk Y c.incl).w g) } }
  refine ⟨c.isColimit.desc s, ?_⟩
  apply c.isColimit.hom_ext
  intro j
  rw [← Category.assoc, c.isColimit.fac]
  exact hm j

end HomotopicalAlgebra.RelativeCellComplex
