/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelBivariant

/-!
# Graded source actions on bivariant coefficient maps

Changing the two coefficient endpoints preserves the actual graded source
actions on the mixed quotient. The left source action changes from `F` to
`F₀`, and the right action changes from `G` to `G₀`. Those changes follow
from native naturality of Yoneda composition with the coefficient components.
The degree and endpoint order are retained, including positive degrees.

No action of arbitrary target classes on the quotient is asserted: the
acting classes are images of actual source Ext classes. No target ideal or
quotient ring is needed.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F₀ F G G₀ : C ⥤ D}
  [F₀.Additive] [F.Additive] [G.Additive] [G₀.Additive]
  [PreservesFiniteLimits F₀] [PreservesFiniteColimits F₀]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
  (α : F ⟶ G) (l : F₀ ⟶ F) (r : G ⟶ G₀)

/-- A bivariant coefficient change preserves a right source class, using its actual image under the new target coefficient functor. -/
theorem bivariantMap_postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (bivariantMap α l r X Z m).comp (postFromSourceMixed α (X := X) γ h) =
      (postFromSourceMixed (bivariantCoefficient α l r) (X := X) γ h).comp
        (bivariantMap α l r X Y n) := by
  apply DFunLike.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [AddMonoidHom.comp_apply, bivariantMap_mk, postFromSourceMixed_mk]
  apply congrArg (fun t => (t : MixedCokernel (bivariantCoefficient α l r) X Z m))
  calc
    ((Ext.mk₀ (l.app X)).comp (z.comp (γ.mapExactFunctor G) h) (zero_add m)).comp
        (Ext.mk₀ (r.app Z)) (add_zero m) =
      (Ext.mk₀ (l.app X)).comp
        ((z.comp (γ.mapExactFunctor G) h).comp (Ext.mk₀ (r.app Z)) (add_zero m))
        (zero_add m) := by
      rw [Ext.comp_assoc_of_third_deg_zero]
    _ = (Ext.mk₀ (l.app X)).comp
        ((z.comp (Ext.mk₀ (r.app Y)) (add_zero n)).comp
          (γ.mapExactFunctor G₀) h) (zero_add m) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
        Ext.mapExactFunctor_comp_mk₀_natTransApp γ r]
    _ = ((Ext.mk₀ (l.app X)).comp
        (z.comp (Ext.mk₀ (r.app Y)) (add_zero n)) (zero_add n)).comp
          (γ.mapExactFunctor G₀) h := by
      symm
      exact Ext.comp_assoc (Ext.mk₀ (l.app X))
        (z.comp (Ext.mk₀ (r.app Y)) (add_zero n)) (γ.mapExactFunctor G₀)
        (zero_add n) h (by simpa only [zero_add] using h)
    _ = (((Ext.mk₀ (l.app X)).comp z (zero_add n)).comp
        (Ext.mk₀ (r.app Y)) (add_zero n)).comp (γ.mapExactFunctor G₀) h := by
      rw [Ext.comp_assoc_of_third_deg_zero]

/-- The contravariant source action is preserved in its original degree order, with the new source coefficient functor. -/
theorem bivariantMap_preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (bivariantMap α l r W Y m).comp (preFromSourceMixed α (Y := Y) φ h) =
      (preFromSourceMixed (bivariantCoefficient α l r) (Y := Y) φ h).comp
        (bivariantMap α l r X Y n) := by
  apply DFunLike.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [AddMonoidHom.comp_apply, bivariantMap_mk, preFromSourceMixed_mk]
  apply congrArg (fun t => (t : MixedCokernel (bivariantCoefficient α l r) W Y m))
  calc
    ((Ext.mk₀ (l.app W)).comp ((φ.mapExactFunctor F).comp z h) (zero_add m)).comp
        (Ext.mk₀ (r.app Y)) (add_zero m) =
      (((Ext.mk₀ (l.app W)).comp (φ.mapExactFunctor F) (zero_add d)).comp z h).comp
        (Ext.mk₀ (r.app Y)) (add_zero m) := by
      congr 1
      symm
      exact Ext.comp_assoc (Ext.mk₀ (l.app W)) (φ.mapExactFunctor F) z
        (zero_add d) h (by simpa only [zero_add] using h)
    _ = (((φ.mapExactFunctor F₀).comp (Ext.mk₀ (l.app X)) (add_zero d)).comp z h).comp
        (Ext.mk₀ (r.app Y)) (add_zero m) := by
      rw [Ext.mapExactFunctor_comp_mk₀_natTransApp φ l]
    _ = (φ.mapExactFunctor F₀).comp
        (((Ext.mk₀ (l.app X)).comp z (zero_add n)).comp
          (Ext.mk₀ (r.app Y)) (add_zero n)) h := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
