/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientForget

/-!
# Original source reindexing of coefficient module-valued Ext

Let $F:\mathcal C\to\mathcal D$ and $K:\mathcal B\to\mathcal C$ be arbitrary functors,
with $\mathcal D$ abelian. A ring map $\theta:A\to\operatorname{End}(F)$ reindexes to
the original whiskered coefficient action on $KF$. Its evaluation at $X\in\mathcal B$
is exactly the original evaluation of $\theta$ at $K(X)$.

The existing restriction-of-scalars comparison therefore gives a natural isomorphism
between the computed module-valued Ext functor for $KF$ and the source reindexing by
$K^{\mathrm{op}}$. Both directions are identity on every original Ext group; neither
functor needs to be additive or exact.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w uB vB u v u' v' uA

namespace CategoryTheory.Functor

variable {B : Type uB} [Category.{vB} B]
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (K : B ⥤ C)

/-- **The original reindexed coefficient ring map.** For arbitrary functors $F,K$
from categories into an abelian category and a ring map $\theta:A\to\operatorname{End}(F)$,
the existing whiskering functor gives the coefficient ring map on $KF$.

Source: derived here.
-/
def coefficientExtReindexRing : A →+* End (K ⋙ F) :=
  (((Functor.whiskeringLeft B C D).obj K).mapEndRingHom F).comp θ

/-- **Original evaluation after source reindexing.** For arbitrary $F,K$ and a
coefficient ring map $\theta$, evaluating the original whiskered action at $X$ is
exactly evaluating $\theta$ at the original object $K(X)$.

Source: derived here.
-/
theorem coefficientExtReindexRing_evaluation (X : B) :
    (((evaluation B D).obj X).mapEndRingHom (K ⋙ F)).comp
        (F.coefficientExtReindexRing θ K) =
      (((evaluation C D).obj (K.obj X)).mapEndRingHom F).comp θ := by
  ext a
  apply End.ext
  rfl

variable (X : B) (n : ℕ)

/-- **The original target-functor reindexing comparison.** For arbitrary $F,K$,
a coefficient ring map $\theta$ and original object $X$, the existing scalar-restriction
comparison identifies the module-valued Ext target for $KF$ with that for $F$ at $K(X)$.

Source: derived here.
-/
def coefficientExtTargetReindexIso :
    (K ⋙ F).coefficientExtTargetFunctor (F.coefficientExtReindexRing θ K) X n ≅
      F.coefficientExtTargetFunctor θ (K.obj X) n :=
  Functor.isoWhiskerLeft (Ext.SourceEnd.functor (F.obj (K.obj X)) n)
    (ModuleCat.restrictScalarsCongr
      (congrArg (fun f : A →+* End (F.obj (K.obj X)) => f.op)
        (F.coefficientExtReindexRing_evaluation θ K X)))

/-- **The original forward reindexing value.** For arbitrary $F,K$ and a coefficient
ring map $\theta$, the computed source-reindexing comparison is identity on every
group $\operatorname{Ext}^n(F(K(X)),Y)$.

Source: derived here.
-/
theorem coefficientExtTargetReindexIso_hom_apply (Y : D)
    (ξ : ((K ⋙ F).coefficientExtTargetFunctor (F.coefficientExtReindexRing θ K) X n).obj Y) :
    (F.coefficientExtTargetReindexIso θ K X n).hom.app Y ξ =
      (show Ext.{w} (F.obj (K.obj X)) Y n from ξ) :=
  ModuleCat.restrictScalarsCongr_hom_app _ (Ext.SourceEnd.object (F.obj (K.obj X)) n Y) ξ

/-- **The original inverse reindexing value.** For arbitrary $F,K$ and a coefficient
ring map $\theta$, the inverse scalar-restriction comparison is identity on the same
original Ext groups.

Source: derived here.
-/
theorem coefficientExtTargetReindexIso_inv_apply (Y : D)
    (ξ : (F.coefficientExtTargetFunctor θ (K.obj X) n).obj Y) :
    (F.coefficientExtTargetReindexIso θ K X n).inv.app Y ξ =
      (show Ext.{w} (F.obj (K.obj X)) Y n from ξ) :=
  ModuleCat.restrictScalarsCongr_inv_app _ (Ext.SourceEnd.object (F.obj (K.obj X)) n Y) ξ

variable {X} {n}

/-- **Original source reindexing of the bifunctor.** For arbitrary functors $F,K$
and a coefficient ring map $\theta$, the computed coefficient module-valued Ext functor
of $KF$ is naturally isomorphic to the original functor of $F$ after $K^{\mathrm{op}}$.
Both component directions retain the original Ext elements.

Source: derived here.
-/
def coefficientExtReindexIso (n : ℕ) :
    (K ⋙ F).coefficientExtFunctor (F.coefficientExtReindexRing θ K) n ≅
      K.op ⋙ F.coefficientExtFunctor θ n :=
  NatIso.ofComponents (fun X => F.coefficientExtTargetReindexIso θ K X.unop n) (by
    intro X X' f
    ext Y ξ
    change (F.coefficientExtTargetReindexIso θ K X'.unop n).hom.app Y
        ((K ⋙ F).coefficientExtSourceMap (F.coefficientExtReindexRing θ K) n f.unop Y ξ) =
      F.coefficientExtSourceMap θ n (K.map f.unop) Y
        ((F.coefficientExtTargetReindexIso θ K X.unop n).hom.app Y ξ)
    simp only [coefficientExtTargetReindexIso_hom_apply, coefficientExtSourceMap_apply])

end CategoryTheory.Functor
