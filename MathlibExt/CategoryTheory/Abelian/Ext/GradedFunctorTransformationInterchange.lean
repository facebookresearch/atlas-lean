/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorTransformationInterchange

/-!
# Graded Yoneda interchange across an arbitrary exact-functor transformation

For exact additive `F,G : C ⥤ D` and `τ : F ⟶ G`, a Yoneda product may
change from `F` to `G` at its actual middle object. Native naturality of
`τ` moves this degree-zero factor across either original Ext class. The
result keeps the two positive degrees, their actual sum, and the original
source/target factors. Neither `τ` nor those factors need be invertible.

This exports product laws, not another Ext change or pairing factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G)

/-- **The actual middle transformation moves across the second graded factor.**
For `α : Ext X Y p`, `β : Ext Y Z q` and `h : p + q = n`,
the mixed product `Fα · [τ_Y] · Gβ` equals `F(α · β) · [τ_Z]`.
Here `C,D` have independent object, Hom and Ext universes.

\(F_*\alpha[\tau_Y]G_*\beta= F_*(\alpha\beta)[\tau_Z]\).

Source: derived here from native exact-functor Ext naturality.
-/
theorem native_middle_transformation_right {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    (α.mapExactFunctor F).comp
        ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h =
      ((α.comp β h).mapExactFunctor F).comp (mk₀ (τ.app Z)) (add_zero n) := by
  calc
    _ = (α.mapExactFunctor F).comp
        ((β.mapExactFunctor F).comp (mk₀ (τ.app Z)) (add_zero q)) h := by
      rw [mapExactFunctor_comp_mk₀_natTransApp β τ]
    _ = ((α.mapExactFunctor F).comp (β.mapExactFunctor F) h).comp
        (mk₀ (τ.app Z)) (add_zero n) :=
      (comp_assoc_of_third_deg_zero (α.mapExactFunctor F)
        (β.mapExactFunctor F) (mk₀ (τ.app Z)) h).symm
    _ = _ := by rw [mapExactFunctor_comp]

/-- **The same actual middle transformation moves across the first graded factor.**
For `α : Ext X Y p`, `β : Ext Y Z q` and `h : p + q = n`,
`Fα · [τ_Y] · Gβ` equals `[τ_X] · G(α · β)` without inverting `τ`.

\(F_*\alpha[\tau_Y]G_*\beta= [\tau_X]G_*(\alpha\beta)\).

Source: derived here from native exact-functor Ext naturality.
-/
theorem native_middle_transformation_left {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    ((α.mapExactFunctor F).comp (mk₀ (τ.app Y)) (add_zero p)).comp
        (β.mapExactFunctor G) h =
      (mk₀ (τ.app X)).comp ((α.comp β h).mapExactFunctor G) (zero_add n) := by
  rw [mapExactFunctor_comp_mk₀_natTransApp α τ, mapExactFunctor_comp]
  exact comp_assoc (mk₀ (τ.app X)) (α.mapExactFunctor G) (β.mapExactFunctor G)
    (zero_add p) h (by simpa only [zero_add] using h)

/-- **Both original graded factorizations represent the same mixed Yoneda product.**
For native classes of degrees `p,q`, the two parenthesizations of
`Fα · [τ_Y] · Gβ` agree in degree `n = p + q`.

\(F_*\alpha\bigl([\tau_Y]G_*\beta\bigr)= \bigl(F_*\alpha[\tau_Y]\bigr)G_*\beta\).

Source: derived here.
-/
theorem native_middle_transformation_two_sides {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    (α.mapExactFunctor F).comp
        ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h =
      ((α.mapExactFunctor F).comp (mk₀ (τ.app Y)) (add_zero p)).comp
        (β.mapExactFunctor G) h :=
  (comp_assoc_of_second_deg_zero (α.mapExactFunctor F)
    (mk₀ (τ.app Y)) (β.mapExactFunctor G) h).symm

/-- **Actual source and target factors retain the mixed graded interchange.**
For `u : X' ⟶ F X`, `g : G Z ⟶ Z'`, the original change of `α · β`
through `F,u,τ_Z ≫ g` equals its mixed `Fα,[τ_Y],Gβ` factorization.

\([u]F_*(\alpha\beta)[g\circ\tau_Z]= [u]F_*\alpha[\tau_Y]G_*\beta[g]\).

Source: derived here.
-/
theorem native_mixed_change_product {X Y Z : C} {X' Z' : D} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n)
    (u : X' ⟶ F.obj X) (g : G.obj Z ⟶ Z') :
    ((mk₀ u).comp ((α.comp β h).mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Z ≫ g)) (add_zero n) =
      ((mk₀ u).comp
        ((α.mapExactFunctor F).comp
          ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h)
        (zero_add n)).comp (mk₀ g) (add_zero n) := by
  rw [native_middle_transformation_right τ α β h]
  simp only [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

/-- **A further original target morphism is compatible with the mixed product law.**
For `g : G Z ⟶ Z'` and `k : Z' ⟶ Z''`, successive target changes
of the mixed native product equal the actual composite `g ≫ k`.

\(\bigl(F_*\alpha[\tau_Y]G_*\beta[g]\bigr)[k]= F_*\alpha[\tau_Y]G_*\beta[k\circ g]\).

Source: derived here.
-/
theorem native_mixed_product_target_comp {X Y Z : C} {Z' Z'' : D} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n)
    (g : G.obj Z ⟶ Z') (k : Z' ⟶ Z'') :
    (((α.mapExactFunctor F).comp
        ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h).comp
        (mk₀ g) (add_zero n)).comp (mk₀ k) (add_zero n) =
      ((α.mapExactFunctor F).comp
        ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h).comp
        (mk₀ (g ≫ k)) (add_zero n) := by
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

/-- **The zero transformation annihilates the actual mixed graded product.**
For native degrees `p,q` and their actual sum `n`, the middle factor
`[(0 : F ⟶ G)_Y]` makes the mixed product zero.

\(F_*\alpha[0]G_*\beta= 0\).

Source: derived here.
-/
theorem native_mixed_product_zero_transformation {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    (α.mapExactFunctor F).comp
        ((mk₀ ((0 : F ⟶ G).app Y)).comp (β.mapExactFunctor G) (zero_add q)) h = 0 := by
  simp only [NatTrans.zero_app, mk₀_zero, zero_comp, comp_zero]

end CategoryTheory.Abelian.Ext.TransformationInterchange
