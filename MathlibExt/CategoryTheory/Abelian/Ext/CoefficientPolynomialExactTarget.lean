/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialTarget
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientExactTarget
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYonedaPairing

/-!
# Exact target transport of polynomial operators and module-valued pairings

An exact additive target functor carries each original polynomial target
operator to the operator of the mapped endomorphism. Its genuine map on Ext
also respects the module-valued Yoneda pairing. No exactness or additivity is
required of the original source functor $F$.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u'' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (H : D ⥤ E)
variable [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **Exact target transport intertwines the polynomial representation.** For
arbitrary $F$, $\theta:A\to\operatorname{End}(F)$ and exact additive $H$, the
original Ext map of $H$ carries the action of $p(b)$ to that of $p(H(b))$ in every
degree $n$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_exactTarget (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ≫
        F.coefficientExtExactTargetMap θ H X Y n =
      F.coefficientExtExactTargetMap θ H X Y n ≫
        ((F ⋙ H).coefficientExtPolynomialRingHom
          (F.coefficientExtExactTargetRing θ H) X (H.obj Y) n
            (H.mapEndRingHom Y b) p).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientExtPolynomialRingHom_apply, coefficientExtExactTargetMap_apply]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, map_polynomialEnd_asHom]

/-- **The exact target pairing is the original mapped product.** For arbitrary
$F$, $\theta$, exact additive $H$ and $p+q=t$, the pairing with the genuine class
$H(\beta)$ after the original Ext map equals the Ext map after pairing by $\beta$.
This is an equality of coefficient-linear maps.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_exactTarget (X : C) {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (β : Ext.{w} Y Z q) :
    ((F ⋙ H).coefficientExtYonedaPairing (F.coefficientExtExactTargetRing θ H)
        X h (β.mapExactFunctor H)).comp (F.coefficientExtExactTargetMap θ H X Y p).hom =
      (F.coefficientExtExactTargetMap θ H X Z t).hom.comp
        (F.coefficientExtYonedaPairing θ X h β) := by
  apply LinearMap.ext
  intro ξ
  exact (F.coefficientExtExactTargetMap_postcomp θ H X β h ξ).symm

/-- **The mapped polynomial operator still commutes with the original coefficients.**
For arbitrary $F$, $\theta$, exact additive $H$, $p\in\mathbb Z[T]$ and
$a\in A^{\mathrm{op}}$, transporting $p(b)(a\xi)$ yields $a$ times the transported
$p(b)\xi$. The coefficient ring in the mapped target is the original whiskered
ring action.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_exactTarget_smul (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p : Polynomial ℤ) (a : Aᵐᵒᵖ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtExactTargetMap θ H X Y n
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom (a • ξ)) =
      a • F.coefficientExtExactTargetMap θ H X Y n
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ) := by
  rw [coefficientExtPolynomialRingHom_smul]
  exact (F.coefficientExtExactTargetMap θ H X Y n).hom.map_smul a _

end CategoryTheory.Functor
