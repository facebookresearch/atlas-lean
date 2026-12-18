/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Native Ext change under an arbitrary exact-functor transformation

For exact additive functors `F,G : C ⥤ D`, the native Ext transformation
law applies to every `τ : F ⟶ G`, including noninvertible transformations.
Actual source and target factors then identify the two original degree-zero
pre/postchanges. Source coefficient squares transport along the same `τ`.

Only native exact-functor maps and Yoneda compositions occur. No new Ext map,
module action, comparison or transformation factory is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uC vC wC uD vD wD uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G)

/-- **An arbitrary native functor transformation intertwines the actual Ext changes.**
For `α : Ext X Y n`, `u : X' ⟶ F X` and `g : G Y ⟶ Y'`,
the `F` change at `u, τ_Y ≫ g` equals the `G` change at `u ≫ τ_X, g`.
No isomorphism hypothesis on `τ` is used.

\([u]F_*\alpha[g\circ\tau_Y]= [\tau_X\circ u]G_*\alpha[g]\).

Source: derived here.
-/
theorem native_change_transformation {X Y : C} {X' Y' : D} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (g : G.obj Y ⟶ Y') :
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Y ≫ g)) (add_zero n) =
      ((mk₀ (u ≫ τ.app X)).comp (α.mapExactFunctor G) (zero_add n)).comp
        (mk₀ g) (add_zero n) := by
  have hn := mapExactFunctor_comp_mk₀_natTransApp α τ
  calc
    _ = (((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Y)) (add_zero n)).comp (mk₀ g) (add_zero n) := by
      rw [← mk₀_comp_mk₀]
      exact (comp_assoc_of_third_deg_zero
        ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n))
        (mk₀ (τ.app Y)) (mk₀ g) (add_zero n)).symm
    _ = ((mk₀ u).comp ((α.mapExactFunctor F).comp (mk₀ (τ.app Y))
        (add_zero n)) (zero_add n)).comp (mk₀ g) (add_zero n) := by
      exact congrArg (fun β : Ext.{wD} X' (G.obj Y) n => β.comp (mk₀ g) (add_zero n))
        (comp_assoc_of_third_deg_zero (mk₀ u) (α.mapExactFunctor F)
          (mk₀ (τ.app Y)) (zero_add n))
    _ = ((mk₀ u).comp ((mk₀ (τ.app X)).comp (α.mapExactFunctor G)
        (zero_add n)) (zero_add n)).comp (mk₀ g) (add_zero n) := by
      exact congrArg (fun β : Ext.{wD} (F.obj X) (G.obj Y) n =>
        ((mk₀ u).comp β (zero_add n)).comp (mk₀ g) (add_zero n)) hn
    _ = _ := congrArg (fun β : Ext.{wD} X' (G.obj Y) n => β.comp (mk₀ g) (add_zero n))
      (mk₀_comp_mk₀_assoc u (τ.app X) (α.mapExactFunctor G))

/-- **Actual source and target factorizations give equality of the native changes.**
For `u' = u ≫ τ_X` and `g = τ_Y ≫ g'`, the original changes
formed with `F,u,g` and `G,u',g'` agree in every Ext degree.

\(u\prime= \tau_X\circ u, \ g= g\prime\circ\tau_Y\Longrightarrow\Phi_F= \Phi_G\).

Source: derived here.
-/
theorem native_change_transformation_factors {X Y : C} {X' Y' : D} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (u' : X' ⟶ G.obj X)
    (g : F.obj Y ⟶ Y') (g' : G.obj Y ⟶ Y')
    (hu : u' = u ≫ τ.app X) (hg : g = τ.app Y ≫ g') :
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n) =
      ((mk₀ u').comp (α.mapExactFunctor G) (zero_add n)).comp (mk₀ g') (add_zero n) := by
  rw [hu, hg]
  exact native_change_transformation τ α u g'

/-- **The original coefficient-source square transports along an arbitrary transformation.**
For rings `A,B`, `χ : A → B`, source representations `ρ,σ` and actual
`σ(χa) ≫ u = u ≫ F(ρa)`, the source `u ≫ τ_X` has the corresponding `G` square.

\((\tau_X\circ u)\circ\sigma(\chi a)= G(\rho a)\circ(\tau_X\circ u)\).

Source: derived here.
-/
theorem native_source_coefficient_square_transformation
    {A : Type uA} [Ring A] {B : Type uB} [Ring B] {X : C} {X' : D}
    (ρ : A →+* End X) (σ : B →+* End X') (χ : A →+* B)
    (u : X' ⟶ F.obj X)
    (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom) (a : A) :
    (σ (χ a)).asHom ≫ (u ≫ τ.app X) =
      (u ≫ τ.app X) ≫ G.map (ρ a).asHom := by
  rw [← Category.assoc, hu a, Category.assoc, τ.naturality, Category.assoc]

/-- **Two successive noninvertible native transformations retain the same original order.**
For exact `F,G,H`, transformations `τ : F ⟶ G`, `υ : G ⟶ H`, source `u`
and target `g`, the direct composite transformation uses `u ≫ τ_X ≫ υ_X`
and `τ_Y ≫ υ_Y ≫ g`, with no inverse transformation required.

\([u]F_*\alpha[g\circ\upsilon_Y\circ\tau_Y]= [\upsilon_X\circ\tau_X\circ u]H_*\alpha[g]\).

Source: derived here.
-/
theorem native_change_transformation_comp
    {H : C ⥤ D} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (υ : G ⟶ H) {X Y : C} {X' Y' : D} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (g : H.obj Y ⟶ Y') :
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Y ≫ υ.app Y ≫ g)) (add_zero n) =
      ((mk₀ (u ≫ τ.app X ≫ υ.app X)).comp (α.mapExactFunctor H) (zero_add n)).comp
        (mk₀ g) (add_zero n) := by
  have h := native_change_transformation (τ ≫ υ) α u g
  simpa only [NatTrans.comp_app, Category.assoc] using h

/-- **The zero transformation has the actual zero source/target change.**
For `τ = 0`, either actual transformed source or target factor is zero,
so the native Ext change vanishes by native pre/postcomposition with zero.

\([u]F_*\alpha[g\circ 0]= 0\).

Source: derived here.
-/
theorem native_change_zero_transformation {X Y : C} {X' Y' : D} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (g : G.obj Y ⟶ Y') :
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
      (mk₀ ((0 : F ⟶ G).app Y ≫ g)) (add_zero n) = 0 := by
  simp

end CategoryTheory.Abelian.Ext.TransformationInterchange
