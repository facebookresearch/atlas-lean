/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientCovariantWindow
meta import Lean.Elab.Tactic.Omega

/-!
# Graded first-variable maps of coefficient Ext windows

An actual source class `Ext(W, X, d)` gives a map from the mixed covariant
window at `X` in degree `n` to the window at `W` in degree `d + n`. The
connecting square is earned by native Yoneda associativity, with its actual
degree equations. No exactness of either quotient window is assumed, and
no projectivity of `W` or `X` is needed to construct this map.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian ComposableArrows

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G) {W X : C} {d : ℕ} (φ : Ext.{eC} W X d)

private theorem graded_pre_square {Y Z : C} {n e m : ℕ}
    (γ : Ext.{eC} Y Z e) (h : n + e = m) :
    AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) γ h) ≫
        AddCommGrpCat.ofHom (preFromSourceMixed α (Y := Z) φ (n := m) rfl) =
      AddCommGrpCat.ofHom (preFromSourceMixed α (Y := Y) φ (n := n) rfl) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := W) γ
          (n := d + n) (m := d + m) (by omega)) := by
  apply AddCommGrpCat.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [postFromSourceMixed_mk, preFromSourceMixed_mk]
  apply congrArg (fun a => (a : MixedCokernel α W Z (d + m)))
  symm
  exact Ext.comp_assoc (φ.mapExactFunctor F) z (γ.mapExactFunctor G)
    rfl h (by omega)

/-- A positive or degree-zero source Ext class maps the whole quotient window, including the actual connecting map, with its native graded degree shift. -/
def covariantMixedWindowGradedPrecomposition {S : ShortComplex C} (hS : S.ShortExact)
    (n : ℕ) : covariantMixedWindow hS X α n (n + 1) rfl ⟶
      covariantMixedWindow hS W α (d + n) (d + n + 1) rfl :=
  homMk₅ (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₁) φ (n := n) rfl))
    (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₂) φ (n := n) rfl))
    (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₃) φ (n := n) rfl))
    (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₁) φ (n := n + 1)
      (m := d + n + 1) (by omega)))
    (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₂) φ (n := n + 1)
      (m := d + n + 1) (by omega)))
    (AddCommGrpCat.ofHom (preFromSourceMixed α (Y := S.X₃) φ (n := n + 1)
      (m := d + n + 1) (by omega)))
    (by simpa only [Nat.add_assoc] using graded_pre_square α φ (Ext.mk₀ S.f) (add_zero n))
    (by simpa only [Nat.add_assoc] using graded_pre_square α φ (Ext.mk₀ S.g) (add_zero n))
    (by simpa only [Nat.add_assoc] using graded_pre_square α φ hS.extClass rfl)
    (by simpa only [Nat.add_assoc] using graded_pre_square α φ (Ext.mk₀ S.f) (add_zero (n + 1)))
    (by simpa only [Nat.add_assoc] using graded_pre_square α φ (Ext.mk₀ S.g) (add_zero (n + 1)))

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
