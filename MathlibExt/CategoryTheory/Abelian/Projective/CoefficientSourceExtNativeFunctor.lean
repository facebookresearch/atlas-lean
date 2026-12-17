/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtTargetLinear
public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtCoherence
public import MathlibExt.CategoryTheory.Abelian.Ext.PrecompTargetLinear

/-!
# Original coefficient models and the Ext bifunctor

For an additive homology- and projective-preserving functor $F:\mathcal C\to\mathcal D$
between abelian categories, the actual projective-model source action of a coefficient
endomorphism is the source map of the existing Ext bifunctor at its component on $X$.
The target-linear operator has the same characteristic.

For a coefficient isomorphism $e:F\cong G$, its actual given-model Ext equivalence is
the component of the existing bifunctor isomorphism at $e_X^{\mathrm{op}}$. Both forward
and inverse maps are retained. This identifies the model computations with the original
Ext functor without introducing another functor or choosing further resolutions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))
variable (M : D) (n : ℕ)

/-- **The source bifunctor characteristic.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective coefficient
models and $a\in\operatorname{End}(F)^{\mathrm{op}}$, the original source action on Ext
is the component of the existing bifunctor map at $(a_X)^{\mathrm{op}}$.

Source: derived here.
-/
theorem coefficientSourceExtAction_extFunctor (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    ((extFunctor (C := D) n).map (a.unop.asHom.app X).op).app M ξ =
      coefficientSourceExtAction P Q ψ φ M n a ξ := by
  change (Ext.mk₀ (a.unop.asHom.app X)).comp ξ (zero_add n) = _
  exact (coefficientSourceExtAction_apply P Q ψ φ M n a ξ).symm

/-- **The target-linear bifunctor characteristic.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective
coefficient models, their target-linear source operator agrees on every class with
the existing Ext bifunctor map of the original coefficient component at $X$.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinear_extFunctor (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtTargetLinear P Q ψ φ M n a ξ =
      ((extFunctor (C := D) n).map (a.unop.asHom.app X).op).app M ξ :=
  (coefficientSourceExtAction_extFunctor P Q ψ φ M n a ξ).symm

/-- **The original target-linear Yoneda chart.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For an actual supplied projective
coefficient model, its source-coefficient operator is the degree-zero target-linear
Yoneda operator of the original coefficient component at $X$.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinear_precompTargetLinear (a : (End F)ᵐᵒᵖ) :
    coefficientSourceExtTargetLinear P Q ψ φ M n a =
      Ext.precompTargetLinear (Ext.mk₀ (a.unop.asHom.app X)) M (zero_add n) := by
  ext ξ
  exact coefficientSourceExtAction_apply P Q ψ φ M n a ξ

variable {G : C ⥤ D} [G.Additive] [G.PreservesHomology] [G.PreservesProjectiveObjects]
variable (QG : ProjectiveResolution (G.obj X))
variable (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
variable (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))

/-- **The coefficient-isomorphism source chart.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For $e:F\cong G$ and actual supplied
projective models, the original forward Ext equivalence is the component of the
existing bifunctor isomorphism obtained from $e_X^{\mathrm{op}}$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_extFunctor (e : F ≅ G)
    (ξ : Ext.{w} (G.obj X) M n) :
    (((extFunctor (C := D) n).mapIso (e.app X).op).app M).hom ξ =
      coefficientNatIsoExtEquiv P Q QG ψ φ ψG φG M n e ξ := by
  change (Ext.mk₀ (e.hom.app X)).comp ξ (zero_add n) = _
  exact (coefficientNatIsoExtEquiv_apply P Q QG ψ φ ψG φG M n e ξ).symm

/-- **The reverse coefficient-isomorphism source chart.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For actual supplied
projective models and $e:F\cong G$, the reverse Ext comparison is the inverse component
of the existing bifunctor isomorphism at $e_X^{\mathrm{op}}$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_symm_extFunctor (e : F ≅ G)
    (ξ : Ext.{w} (F.obj X) M n) :
    (((extFunctor (C := D) n).mapIso (e.app X).op).app M).inv ξ =
      (coefficientNatIsoExtEquiv P Q QG ψ φ ψG φG M n e).symm ξ := by
  change (Ext.mk₀ (e.inv.app X)).comp ξ (zero_add n) = _
  exact (coefficientNatIsoExtEquiv_symm_apply P Q QG ψ φ ψG φG M n e ξ).symm

end CategoryTheory.ProjectiveResolution
