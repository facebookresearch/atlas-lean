/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.GradedFunctorTransformationInterchange
public import Mathlib.CategoryTheory.Whiskering

/-!
# Native exact postcomposition of the original transformation square

An exact additive `H : D ⥤ E` sends an arbitrary `τ : F ⟶ G` to the
native `Functor.whiskerRight τ H`. Its original source and target factors
are the actual images under `H`. The native Ext change, mixed Yoneda
product and coefficient-source square retain those factors in every degree.

The three categories have independent object, Hom and Ext universes.
No comparison isomorphism, inverse transformation or derived-map factory
is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uC vC wC uD vD wD uE vE wE uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) (H : D ⥤ E) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **Exact postcomposition keeps the original arbitrary-transformation Ext change.**
For `α : Ext X Y n`, `u : X' ⟶ F X` and `g : G Y ⟶ Y'`, the actual
`H`-image of the `F,u,τ_Y ≫ g` change is the `G ⋙ H` change at
`H(u) ≫ H(τ_X), H(g)`. No invertibility of `τ`, `u` or `g` is required.

\(H_*\bigl([u]F_*\alpha[g\circ\tau_Y]\bigr)= [H(\tau_X)\circ H(u)](H\circ G)_*\alpha[H(g)]\).

Source: derived here from native Ext change and exact composition.
-/
theorem native_postcomposition_transformation {X Y : C} {X' Y' : D} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (g : G.obj Y ⟶ Y') :
    (((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Y ≫ g)) (add_zero n)).mapExactFunctor H =
      ((mk₀ (H.map u ≫ H.map (τ.app X))).comp
        (α.mapExactFunctor (G ⋙ H)) (zero_add n)).comp (mk₀ (H.map g)) (add_zero n) := by
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    mapExactFunctor_mk₀, ← comp_mapExactFunctor, H.map_comp]
  exact native_change_transformation (CategoryTheory.Functor.whiskerRight τ H)
    α (H.map u) (H.map g)

/-- **Exact postcomposition retains both native middle-product factors.**
For `α : Ext X Y p`, `β : Ext Y Z q` and `h : p + q = n`, the actual
`H`-image of `Fα · [τ_Y] · Gβ` uses the two composite functors and
the original image `H(τ_Y)` in the same degree `n`.

\(H_*(F_*\alpha[\tau_Y]G_*\beta)= (H\circ F)_*\alpha[H(\tau_Y)](H\circ G)_*\beta\).

Source: derived here.
-/
theorem native_mixed_product_postcomposition {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    ((α.mapExactFunctor F).comp
        ((mk₀ (τ.app Y)).comp (β.mapExactFunctor G) (zero_add q)) h).mapExactFunctor H =
      (α.mapExactFunctor (F ⋙ H)).comp
        ((mk₀ (H.map (τ.app Y))).comp (β.mapExactFunctor (G ⋙ H)) (zero_add q)) h := by
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    comp_mapExactFunctor, comp_mapExactFunctor]

/-- **The native mixed-product endpoint square survives exact postcomposition.**
For degrees `p,q` and their actual sum `n`, the mixed product under
`F ⋙ H,G ⋙ H` equals `H(F(α · β)) · [H(τ_Z)]`.

\((H\circ F)_*\alpha[H(\tau_Y)](H\circ G)_*\beta= H_*(F_*(\alpha\beta))[H(\tau_Z)]\).

Source: derived here.
-/
theorem native_mixed_product_postcomposition_endpoint {X Y Z : C} {p q n : ℕ}
    (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = n) :
    (α.mapExactFunctor (F ⋙ H)).comp
        ((mk₀ (H.map (τ.app Y))).comp (β.mapExactFunctor (G ⋙ H)) (zero_add q)) h =
      (((α.comp β h).mapExactFunctor F).mapExactFunctor H).comp
        (mk₀ (H.map (τ.app Z))) (add_zero n) := by
  have hτ := native_middle_transformation_right
    (CategoryTheory.Functor.whiskerRight τ H) α β h
  simpa only [comp_mapExactFunctor] using hτ

/-- **Exact postcomposition retains the actual transported coefficient-source square.**
For rings `A,B`, `ρ : A → End X`, `σ : B → End X'`, scalar map `χ`
and the original source square at `u`, its image uses the actual source
`H(u) ≫ H(τ_X)` and composite functor `G ⋙ H`.

\(H(\tau_X\circ u)\circ H(\sigma(\chi a))= (H\circ G)(\rho a)\circ H(\tau_X\circ u)\).

Source: derived here.
-/
theorem native_postcomposition_coefficient_transformation
    {A : Type uA} [Ring A] {B : Type uB} [Ring B] {X : C} {X' : D}
    (ρ : A →+* End X) (σ : B →+* End X') (χ : A →+* B)
    (u : X' ⟶ F.obj X)
    (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom) (a : A) :
    H.map (σ (χ a)).asHom ≫ (H.map u ≫ H.map (τ.app X)) =
      (H.map u ≫ H.map (τ.app X)) ≫ (G ⋙ H).map (ρ a).asHom := by
  have h := congrArg (fun f : X' ⟶ G.obj X => H.map f)
    (native_source_coefficient_square_transformation τ ρ σ χ u hu a)
  simpa only [Functor.map_comp, Functor.comp_map] using h

end CategoryTheory.Abelian.Ext.TransformationInterchange
