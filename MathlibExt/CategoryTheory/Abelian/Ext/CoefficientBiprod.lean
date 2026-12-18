/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYoneda

/-!
# The original binary Ext chart with coefficient modules

Let $F:\mathcal C\to\mathcal D$ be arbitrary, $\mathcal D$ abelian and
$\theta:A\to\operatorname{End}(F)$ a ring map. The existing binary Ext chart on the
target is linear over the original restricted coefficient ring $A^{\mathrm{op}}$.
It retains the original two projections and its inverse retains the original two
inclusions and addition.

Original source maps $F(f)$ and higher right Yoneda products commute with this chart.
The construction enriches the existing Ext chart and requires neither additivity nor
exactness of the arbitrary source-object functor $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (M N : D) (n : ℕ)

/-- **The existing binary chart is coefficient-linear.** For arbitrary $F$ into
an abelian category and a ring map $\theta:A\to\operatorname{End}(F)$, the existing
Ext chart at $M\oplus N$ is linear over the restricted coefficient ring at $X$.

Source: derived here.
-/
def coefficientExtTargetBiprodLinearEquiv :
    (F.coefficientExtTargetFunctor θ X n).obj (M ⊞ N) ≃ₗ[Aᵐᵒᵖ]
      (F.coefficientExtTargetFunctor θ X n).obj M ×
        (F.coefficientExtTargetFunctor θ X n).obj N :=
  (Ext.addEquivBiprod (X := F.obj X) (Y₁ := M) (Y₂ := N) (n := n)).toLinearEquiv (by
    intro a ξ
    apply Prod.ext
    · exact ((F.coefficientExtTargetFunctor θ X n).map biprod.fst).hom.map_smul a ξ
    · exact ((F.coefficientExtTargetFunctor θ X n).map biprod.snd).hom.map_smul a ξ)

/-- **The original two projection values.** For arbitrary $F$ and a coefficient
ring map $\theta$, the coefficient-linear binary Ext chart reads the two original
postcomposition projections at $M\oplus N$.

Source: derived here.
-/
theorem coefficientExtTargetBiprodLinearEquiv_apply
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj (M ⊞ N)) :
    F.coefficientExtTargetBiprodLinearEquiv θ X M N n ξ =
      ((show Ext.{w} (F.obj X) (M ⊞ N) n from ξ).comp (Ext.mk₀ biprod.fst) (add_zero n),
        (show Ext.{w} (F.obj X) (M ⊞ N) n from ξ).comp (Ext.mk₀ biprod.snd) (add_zero n)) := rfl

/-- **The original inverse values.** For arbitrary $F$ and a coefficient ring map
$\theta$, the inverse coefficient-linear binary chart is the sum of original
postcomposition by the two inclusions into $M\oplus N$.

Source: derived here.
-/
theorem coefficientExtTargetBiprodLinearEquiv_symm_apply
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj M)
    (ζ : (F.coefficientExtTargetFunctor θ X n).obj N) :
    (F.coefficientExtTargetBiprodLinearEquiv θ X M N n).symm (ξ, ζ) =
      (show Ext.{w} (F.obj X) M n from ξ).comp (Ext.mk₀ biprod.inl) (add_zero n) +
        (show Ext.{w} (F.obj X) N n from ζ).comp (Ext.mk₀ biprod.inr) (add_zero n) := rfl

variable {X} {X' : C}

/-- **The original source map in both coordinates.** For arbitrary $F$,
a coefficient ring map $\theta$ and $f:X'\to X$, the coefficient-linear binary
chart intertwines the original source map with its original two coordinate maps.

Source: derived here.
-/
theorem coefficientExtTargetBiprodLinearEquiv_source (f : X' ⟶ X)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj (M ⊞ N)) :
    F.coefficientExtTargetBiprodLinearEquiv θ X' M N n
        (F.coefficientExtSourceMap θ n f (M ⊞ N) ξ) =
      (F.coefficientExtSourceMap θ n f M
          (F.coefficientExtTargetBiprodLinearEquiv θ X M N n ξ).1,
        F.coefficientExtSourceMap θ n f N
          (F.coefficientExtTargetBiprodLinearEquiv θ X M N n ξ).2) := by
  apply Prod.ext
  · exact Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (F.map f)) ξ (Ext.mk₀ biprod.fst)
      (zero_add n)
  · exact Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (F.map f)) ξ (Ext.mk₀ biprod.snd)
      (zero_add n)

/-- **Original higher right factors in both coordinates.** For arbitrary $F$,
a coefficient ring map $\theta$ and $\beta\in\operatorname{Ext}^q(Y,M\oplus N)$,
the coefficient-linear binary chart retains the two original coordinate Yoneda products.

Source: derived here.
-/
theorem coefficientExtTargetBiprodLinearEquiv_product {Y : D} {p q t : ℕ}
    (h : p + q = t) (ξ : Ext.{w} (F.obj X) Y p) (β : Ext.{w} Y (M ⊞ N) q) :
    F.coefficientExtTargetBiprodLinearEquiv θ X M N t (ξ.comp β h) =
      (ξ.comp (β.comp (Ext.mk₀ biprod.fst) (add_zero q)) h,
        ξ.comp (β.comp (Ext.mk₀ biprod.snd) (add_zero q)) h) := by
  apply Prod.ext
  · exact Ext.comp_assoc_of_third_deg_zero ξ β (Ext.mk₀ biprod.fst) h
  · exact Ext.comp_assoc_of_third_deg_zero ξ β (Ext.mk₀ biprod.snd) h

end CategoryTheory.Functor
