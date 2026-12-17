/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientConnecting
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientExactTarget

/-!
# Original coefficient-linear connecting maps under exact target transport

Let the coefficient-source functor $F$ be arbitrary and let $H$ be an additive exact
functor between the abelian target categories, using a common Ext universe. The
original coefficient-linear Ext maps of $H$ retain the connecting operator of every
original target short exact sequence, with its actual mapped Yoneda class.

The resulting square keeps both the original Ext maps and the actual target sequence.
Exactness is required of $H$, while $F$ still acts only on its original objects and
morphisms and need not be additive or exact.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' u'' v'' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (H : D ⥤ E)
variable [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable (X : C) {S : ShortComplex D} (hS : S.ShortExact)

/-- **The original coefficient-linear connecting square.** For arbitrary $F$,
a coefficient ring map $\theta$, additive exact $H$ and an actual target short
exact sequence $S$, the original Ext maps of $H$ intertwine the original connecting
operator with that of the actual mapped short exact sequence.

Source: derived here.
-/
theorem coefficientExtConnecting_exactTarget (n m : ℕ) (h : n + 1 = m) :
    F.coefficientExtConnecting θ X hS n m h ≫ F.coefficientExtExactTargetMap θ H X S.X₁ m =
      F.coefficientExtExactTargetMap θ H X S.X₃ n ≫
        (F ⋙ H).coefficientExtConnecting (F.coefficientExtExactTargetRing θ H) X
          (hS.map_of_exact H) n m h := by
  ext ξ
  change (ξ.comp hS.extClass h).mapExactFunctor H =
    (ξ.mapExactFunctor H).comp (hS.map_of_exact H).extClass h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

end CategoryTheory.Functor
