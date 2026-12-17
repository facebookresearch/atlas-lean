/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
**Ext restriction through an exact right adjoint.**

Let $F:C\to D$ be left adjoint to $G:D\to C$ between abelian categories.
If $G$ is additive and exact, applying $G$ to an Ext class and pulling back along
the unit gives $\operatorname{Ext}^n_D(FX,Y)\to\operatorname{Ext}^n_C(X,GY)$.
The construction does not require exactness or additivity of $F$.

It agrees with the adjunction Hom comparison in degree zero, is contravariantly
natural in $X$, and commutes with arbitrary Yoneda products in the target variable.
The two Ext universes may be independently specified.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)

/-- **Restriction of Ext through the adjunction unit.**

For $F\dashv G$ between abelian categories with $G$ additive and exact,
define $\rho^n_{X,Y}:\operatorname{Ext}^n_D(FX,Y)\to\operatorname{Ext}^n_C(X,GY)$
by $\rho(e)=\eta_X^*G(e)$, where $\eta_X:X\to GFX$ is the unit.
Exactness of $F$ is not an assumption.

Source: derived here.
-/
def extRestriction (X : C) (Y : D) (n : ℕ) :
    Ext.{wD} (F.obj X) Y n →+ Ext.{wC} X (G.obj Y) n :=
  ((Ext.mk₀ (adj.unit.app X)).precomp (G.obj Y) (zero_add n)).comp
    (G.mapExtAddHom (F.obj X) Y n)

/-- **Original unit and exact-functor formula for Ext restriction.**

For $F\dashv G$ with exact additive $G$, $e\in\operatorname{Ext}^n_D(FX,Y)$
maps to the Yoneda product of $\eta_X\in\operatorname{Ext}^0_C(X,GFX)$
and the original exact-functor image $G(e)$.

Source: derived here.
-/
theorem extRestriction_apply {X : C} {Y : D} {n : ℕ} (e : Ext.{wD} (F.obj X) Y n) :
    adj.extRestriction X Y n e =
      (Ext.mk₀ (adj.unit.app X)).comp (e.mapExactFunctor G) (zero_add n) := rfl

/-- **Degree-zero agreement with the Hom adjunction.**

For $F\dashv G$ with exact additive $G$ and $f:FX\to Y$, the restriction of
$\operatorname{Ext}^0$ sends $[f]$ to the degree-zero class of its adjoint
$X\to GY$. No exactness of $F$ is used.

Source: derived here.
-/
theorem extRestriction_mk₀ {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    adj.extRestriction X Y 0 (Ext.mk₀ f) = Ext.mk₀ (adj.homEquiv X Y f) := by
  simp only [extRestriction_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
    Adjunction.homEquiv_unit]

/-- **Source naturality through the original unit square.**

For $F\dashv G$ with exact additive $G$, $f:X'\to X$ and
$e\in\operatorname{Ext}^n_D(FX,Y)$, restriction commutes with pullback by
$F(f)$ and $f$. The required square is naturality of the adjunction unit.

Source: derived here.
-/
theorem extRestriction_naturality_left {X' X : C} {Y : D} {n : ℕ}
    (f : X' ⟶ X) (e : Ext.{wD} (F.obj X) Y n) :
    adj.extRestriction X' Y n ((Ext.mk₀ (F.map f)).comp e (zero_add n)) =
      (Ext.mk₀ f).comp (adj.extRestriction X Y n e) (zero_add n) := by
  rw [extRestriction_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc, ← adj.unit.naturality f,
    extRestriction_apply, Ext.mk₀_comp_mk₀_assoc]

/-- **Yoneda product compatibility in the target variable.**

For $F\dashv G$ with exact additive $G$, $e\in\operatorname{Ext}^a_D(FX,Y)$,
$e'\in\operatorname{Ext}^b_D(Y,Y')$ and $a+b=c$, restriction satisfies
$\rho(e e')=\rho(e)G(e')$. The multiplication order and degrees are the
original Yoneda composition order.

Source: derived here.
-/
theorem extRestriction_naturality_right {X : C} {Y Y' : D} {a b c : ℕ}
    (e : Ext.{wD} (F.obj X) Y a) (e' : Ext.{wD} Y Y' b) (h : a + b = c) :
    adj.extRestriction X Y' c (e.comp e' h) =
      (adj.extRestriction X Y a e).comp (e'.mapExactFunctor G) h := by
  simpa only [extRestriction_apply, Ext.mapExactFunctor_comp] using
    (Ext.comp_assoc (Ext.mk₀ (adj.unit.app X)) (e.mapExactFunctor G)
      (e'.mapExactFunctor G) (zero_add a) h (by simpa only [zero_add] using h)).symm

/-- **Coefficient-map naturality as a degree-zero Yoneda product.**

For $F\dashv G$ with exact additive $G$, $e\in\operatorname{Ext}^n_D(FX,Y)$
and $g:Y\to Y'$, restriction commutes with postcomposition by $g$ and $G(g)$.

Source: derived here.
-/
theorem extRestriction_naturality_right₀ {X : C} {Y Y' : D} {n : ℕ}
    (e : Ext.{wD} (F.obj X) Y n) (g : Y ⟶ Y') :
    adj.extRestriction X Y' n (e.comp (Ext.mk₀ g) (add_zero n)) =
      (adj.extRestriction X Y n e).comp (Ext.mk₀ (G.map g)) (add_zero n) := by
  simpa only [Ext.mapExactFunctor_mk₀] using
    adj.extRestriction_naturality_right e (Ext.mk₀ g) (add_zero n)

end CategoryTheory.Adjunction
