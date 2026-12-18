/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientReindex
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientRestriction

/-!
# Higher Yoneda operators under original coefficient and source reindexing

For an arbitrary functor from a category to an abelian category and a ring map into
its natural endomorphisms, higher right Yoneda operators are coefficient-linear.
The original source-reindexing and coefficient-restriction isomorphisms retain these
operators in every compatible pair of degrees.

Each comparison has the original identity values on Ext groups. The higher squares
therefore retain the original Yoneda products and module structures, with no exactness
or additivity required of the arbitrary coefficient-source functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w uB vB u v u' v' uA uR

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)

/-- **Original coefficient restriction retains every higher operator.** For
arbitrary $F$, a coefficient ring map $\theta$, $r:B\to A$ and a higher Ext factor
$\beta$, the existing restriction isomorphisms intertwine the original right
Yoneda operators between their coefficient-module groups.

Source: derived here.
-/
theorem coefficientExtPostcomp_restriction {B : Type uR} [Ring B] (r : B →+* A)
    (X : C) {Y Z : D} {p q t : ℕ} (β : Ext.{w} Y Z q) (h : p + q = t) :
    F.coefficientExtPostcomp (θ.comp r) X β h ≫
        (F.coefficientExtTargetRestrictionIso θ r X t).hom.app Z =
      (F.coefficientExtTargetRestrictionIso θ r X p).hom.app Y ≫
        (ModuleCat.restrictScalars r.op).map (F.coefficientExtPostcomp θ X β h) := by
  ext ξ
  change (F.coefficientExtTargetRestrictionIso θ r X t).hom.app Z
      (F.coefficientExtPostcomp (θ.comp r) X β h ξ) =
    (ModuleCat.restrictScalars r.op).map (F.coefficientExtPostcomp θ X β h)
      ((F.coefficientExtTargetRestrictionIso θ r X p).hom.app Y ξ)
  simp only [coefficientExtTargetRestrictionIso_hom_apply,
    ModuleCat.restrictScalars.map_apply, coefficientExtPostcomp_apply]

variable {B : Type uB} [Category.{vB} B]

/-- **Original source reindexing retains every higher operator.** For arbitrary
$F$, a coefficient ring map $\theta$, $K:\mathcal B\to\mathcal C$ and a higher Ext
factor $\beta$, the original source-reindexing isomorphisms intertwine the same
right Yoneda operators at $X$ and $K(X)$ in every compatible degree.

Source: derived here.
-/
theorem coefficientExtPostcomp_reindex (K : B ⥤ C) (X : B)
    {Y Z : D} {p q t : ℕ} (β : Ext.{w} Y Z q) (h : p + q = t) :
    (K ⋙ F).coefficientExtPostcomp (F.coefficientExtReindexRing θ K) X β h ≫
        (F.coefficientExtTargetReindexIso θ K X t).hom.app Z =
      (F.coefficientExtTargetReindexIso θ K X p).hom.app Y ≫
        F.coefficientExtPostcomp θ (K.obj X) β h := by
  ext ξ
  change (F.coefficientExtTargetReindexIso θ K X t).hom.app Z
      ((K ⋙ F).coefficientExtPostcomp (F.coefficientExtReindexRing θ K) X β h ξ) =
    F.coefficientExtPostcomp θ (K.obj X) β h
      ((F.coefficientExtTargetReindexIso θ K X p).hom.app Y ξ)
  simp only [coefficientExtTargetReindexIso_hom_apply, coefficientExtPostcomp_apply]

end CategoryTheory.Functor
