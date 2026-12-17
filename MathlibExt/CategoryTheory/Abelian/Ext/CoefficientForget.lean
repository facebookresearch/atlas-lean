/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientSourceFunctor

/-!
# The original Ext bifunctor after forgetting coefficient modules

Let $F:\mathcal C\to\mathcal D$ be arbitrary, with $\mathcal C$ a category and
$\mathcal D$ abelian, and let $\theta:A\to\operatorname{End}(F)$ be a ring map.
Forgetting the coefficient module structure in the module-valued Ext bifunctor gives
the original composite of $F^{\mathrm{op}}$ with the existing Ext bifunctor of $\mathcal D$.

Every component is identity on the original Ext group. Both original source maps
$F(f)$ and target maps are retained; this is a comparison of the computed module
structure, without a map on Ext induced by the possibly nonexact functor $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (n : ℕ)

/-- **The original group-valued bifunctor.** For an arbitrary coefficient functor
from a category to an abelian category and $\theta:A\to\operatorname{End}(F)$, forgetting
the module-valued Ext lift recovers the existing Ext bifunctor after $F^{\mathrm{op}}$.

Source: derived here.
-/
def coefficientExtFunctorForgetIso :
    F.coefficientExtFunctor θ n ⋙
        (Functor.whiskeringRight D (ModuleCat.{w} Aᵐᵒᵖ) AddCommGrpCat.{w}).obj
          (forget₂ (ModuleCat.{w} Aᵐᵒᵖ) AddCommGrpCat.{w}) ≅
      F.op ⋙ extFunctor (C := D) n :=
  NatIso.ofComponents (fun X => F.coefficientExtTargetFunctorForgetIso θ X.unop n) (by
    intro X X' f
    ext Y ξ
    rfl)

/-- **The original forward group value.** For arbitrary $F$ and a coefficient ring
map $\theta$, the forward component of the forgetful bifunctor comparison is identity
on every original group $\operatorname{Ext}^n(F(X),Y)$.

Source: derived here.
-/
@[simp] theorem coefficientExtFunctorForgetIso_hom_apply (X : Cᵒᵖ) (Y : D)
    (ξ : Ext.{w} (F.obj X.unop) Y n) :
    ((F.coefficientExtFunctorForgetIso θ n).hom.app X).app Y ξ = ξ := rfl

/-- **The original inverse group value.** For arbitrary $F$ and a coefficient ring
map $\theta$, the inverse component of the computed forgetful bifunctor comparison is
also identity on the original Ext group in every source and target object.

Source: derived here.
-/
@[simp] theorem coefficientExtFunctorForgetIso_inv_apply (X : Cᵒᵖ) (Y : D)
    (ξ : Ext.{w} (F.obj X.unop) Y n) :
    ((F.coefficientExtFunctorForgetIso θ n).inv.app X).app Y ξ = ξ := rfl

end CategoryTheory.Functor
