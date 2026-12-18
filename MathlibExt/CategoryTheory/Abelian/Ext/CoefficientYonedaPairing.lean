/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYoneda

/-!
# Module-valued Yoneda pairings for arbitrary source functors

For an arbitrary functor $F$ into an abelian category and a ring map
$\theta:A\to\operatorname{End}(F)$, right Yoneda multiplication gives an additive
map from $\operatorname{Ext}^q(Y,Z)$ to the module of $A^{\mathrm{op}}$-linear maps
between the original degree-$p$ and degree-$(p+q)$ coefficient modules at $F(X)$.
Both factors retain their original Ext classes.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)

/-- **The additive family of coefficient-linear Yoneda maps.** For arbitrary $F$,
$\theta:A\to\operatorname{End}(F)$ and $p+q=t$, a class
$\beta\in\operatorname{Ext}^q(Y,Z)$ determines the original $A^{\mathrm{op}}$-linear
map $\xi\mapsto\xi\beta$ from degree $p$ to degree $t$ at $F(X)$.

Source: derived here.
-/
def coefficientExtYonedaPairing {Y Z : D} {p q t : ℕ} (h : p + q = t) :
    Ext.{w} Y Z q →+
      ((F.coefficientExtTargetFunctor θ X p).obj Y →ₗ[Aᵐᵒᵖ]
        (F.coefficientExtTargetFunctor θ X t).obj Z) where
  toFun β := (F.coefficientExtPostcomp θ X β h).hom
  map_zero' := by
    apply LinearMap.ext
    intro ξ
    exact Ext.comp_zero ξ Z q t h
  map_add' β γ := by
    apply LinearMap.ext
    intro ξ
    exact Ext.comp_add _ _ _ _

/-- **The pairing reads the original Yoneda product.** For arbitrary $F$, $\theta$
and $p+q=t$, the additive family of linear maps sends the original pair
$(\xi,\beta)$ to its original Yoneda class $\xi\beta$.

Source: derived here.
-/
@[simp] theorem coefficientExtYonedaPairing_apply {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (β : Ext.{w} Y Z q)
    (ξ : (F.coefficientExtTargetFunctor θ X p).obj Y) :
    F.coefficientExtYonedaPairing θ X h β ξ =
      (show Ext.{w} (F.obj X) Y p from ξ).comp β h := rfl

/-- **The second variable is additive.** For arbitrary $F$, $\theta$ and $p+q=t$,
Yoneda pairing with $\beta+\gamma$ is the sum of the actual coefficient-linear
maps associated with $\beta$ and $\gamma$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_add {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (β γ : Ext.{w} Y Z q) :
    F.coefficientExtYonedaPairing θ X h (β + γ) =
      F.coefficientExtYonedaPairing θ X h β +
        F.coefficientExtYonedaPairing θ X h γ :=
  (F.coefficientExtYonedaPairing θ X h).map_add β γ

/-- **The first variable is coefficient-linear.** For arbitrary $F$, $\theta$,
$p+q=t$, $a\in A^{\mathrm{op}}$ and an original class $\beta$, pairing sends
$(a\xi,\beta)$ to $a(\xi\beta)$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_smul {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (β : Ext.{w} Y Z q) (a : Aᵐᵒᵖ)
    (ξ : (F.coefficientExtTargetFunctor θ X p).obj Y) :
    F.coefficientExtYonedaPairing θ X h β (a • ξ) =
      a • F.coefficientExtYonedaPairing θ X h β ξ :=
  (F.coefficientExtYonedaPairing θ X h β).map_smul a ξ

/-- **Associativity of the actual module-valued pairing.** For arbitrary $F$,
$\theta$, classes $\beta\in\operatorname{Ext}^q(Y,Z)$ and
$\gamma\in\operatorname{Ext}^r(Z,W)$, successive pairings agree with pairing by
$\beta\gamma$. The displayed degree equalities retain the original classes.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_comp {Y Z W : D} {p q r s v t : ℕ}
    (β : Ext.{w} Y Z q) (γ : Ext.{w} Z W r)
    (hpq : p + q = s) (hqr : q + r = v) (ht : p + q + r = t) :
    (F.coefficientExtYonedaPairing θ X (show s + r = t by omega) γ).comp
        (F.coefficientExtYonedaPairing θ X hpq β) =
      F.coefficientExtYonedaPairing θ X (show p + v = t by omega)
        (β.comp γ hqr) := by
  apply LinearMap.ext
  intro ξ
  exact Ext.comp_assoc ξ β γ hpq hqr ht

end CategoryTheory.Functor
