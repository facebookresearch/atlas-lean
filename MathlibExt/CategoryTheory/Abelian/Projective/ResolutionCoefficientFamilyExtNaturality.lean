/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyNaturality

/-!
# Two-sided Ext naturality on supplied coefficient models

Let $\tau:F\Rightarrow G$ be a transformation of additive functors preserving homology
and projectives between abelian categories. For supplied projective-resolution models,
write $\kappa_X,\kappa_Y$ for its transported coefficient maps. Any augmented lifts
$a_F,a_G$ of a source map $f:X\to Y$ satisfy
$a_F^*\kappa_Y^*=\kappa_X^*a_G^*$ on every Ext group.

This equality retains a target map $b:M\to N$ and, more generally, a right Yoneda
factor $\beta\in\operatorname{Ext}^q(M,N)$. The source and coefficient transformations
are the original augmented maps in the same supplied families.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X Y : C} (PX : ProjectiveResolution X) (PY : ProjectiveResolution Y)
variable (QFX : ProjectiveResolution (F.obj X)) (QFY : ProjectiveResolution (F.obj Y))
variable (QGX : ProjectiveResolution (G.obj X)) (QGY : ProjectiveResolution (G.obj Y))
variable {M N : D}

/-- For projective comparison models of $X,Y$ and additive coefficient functors
$F,G$ preserving homology and projectives, let $\kappa_X,\kappa_Y$ be the transported
maps of $\tau:F\Rightarrow G$. Any augmented lifts $a_F,a_G$ of $F(f),G(f)$ give
$a_F^*\kappa_Y^*\xi=\kappa_X^*a_G^*\xi$ for every
$\xi\in\operatorname{Ext}^n(G(Y),M)$.

Source: derived here.
-/
theorem coefficientConjugateFamilyNaturality_chainExtAction
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φGX : ProjectiveResolution.Hom (G.mapProjectiveResolution PX) QGX (𝟙 (G.obj X)))
    (ψFY : ProjectiveResolution.Hom QFY (F.mapProjectiveResolution PY) (𝟙 (F.obj Y)))
    (φGY : ProjectiveResolution.Hom (G.mapProjectiveResolution PY) QGY (𝟙 (G.obj Y)))
    (τ : F ⟶ G) {f : X ⟶ Y}
    (aF : ProjectiveResolution.Hom QFX QFY (F.map f))
    (aG : ProjectiveResolution.Hom QGX QGY (G.map f))
    (n : ℕ) (ξ : Ext.{w} (G.obj Y) M n) :
    chainExtAction QFX QFY aF.hom M n
        (chainExtAction QFY QGY (coefficientConjugateHom PY QFY QGY ψFY φGY τ).hom M n ξ) =
      chainExtAction QFX QGX (coefficientConjugateHom PX QFX QGX ψFX φGX τ).hom M n
        (chainExtAction QGX QGY aG.hom M n ξ) := by
  rw [← chainExtAction_comp, ← chainExtAction_comp]
  exact chainExtAction_homotopy QFX QGY
    (coefficientConjugateFamilyNaturalityHomotopy PX PY QFX QFY QGX QGY
      ψFX φGX ψFY φGY τ aF aG) n ξ

/-- For projective coefficient comparison models and a source map $f:X\to Y$ with
augmented lifts $a_F,a_G$, the maps of $\tau:F\Rightarrow G$ retain any target map
$b:M\to N$: source pullback and target postcomposition give
$a_F^*\kappa_Y^*(b_*\xi)=b_*\kappa_X^*a_G^*\xi$ for
$\xi\in\operatorname{Ext}^n(G(Y),M)$.

Source: derived here.
-/
theorem coefficientConjugateFamilyNaturality_two_sided
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φGX : ProjectiveResolution.Hom (G.mapProjectiveResolution PX) QGX (𝟙 (G.obj X)))
    (ψFY : ProjectiveResolution.Hom QFY (F.mapProjectiveResolution PY) (𝟙 (F.obj Y)))
    (φGY : ProjectiveResolution.Hom (G.mapProjectiveResolution PY) QGY (𝟙 (G.obj Y)))
    (τ : F ⟶ G) {f : X ⟶ Y}
    (aF : ProjectiveResolution.Hom QFX QFY (F.map f))
    (aG : ProjectiveResolution.Hom QGX QGY (G.map f))
    (n : ℕ) (ξ : Ext.{w} (G.obj Y) M n) (b : M ⟶ N) :
    chainExtAction QFX QFY aF.hom N n
        (chainExtAction QFY QGY (coefficientConjugateHom PY QFY QGY ψFY φGY τ).hom N n
          (ξ.comp (Ext.mk₀ b) (add_zero n))) =
      (chainExtAction QFX QGX (coefficientConjugateHom PX QFX QGX ψFX φGX τ).hom M n
        (chainExtAction QGX QGY aG.hom M n ξ)).comp (Ext.mk₀ b) (add_zero n) := by
  rw [coefficientConjugateFamilyNaturality_chainExtAction]
  rw [chainExtAction_coefficient, chainExtAction_coefficient]

/-- For projective coefficient comparison models and augmented lifts of $f:X\to Y$,
the naturality maps of $\tau:F\Rightarrow G$ retain a right Yoneda factor
$\beta\in\operatorname{Ext}^q(M,N)$:
$a_F^*\kappa_Y^*(\beta\circ\xi)=\beta\circ\kappa_X^*a_G^*\xi$ for
$\xi\in\operatorname{Ext}^p(G(Y),M)$.

Source: derived here.
-/
theorem coefficientConjugateFamilyNaturality_product
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φGX : ProjectiveResolution.Hom (G.mapProjectiveResolution PX) QGX (𝟙 (G.obj X)))
    (ψFY : ProjectiveResolution.Hom QFY (F.mapProjectiveResolution PY) (𝟙 (F.obj Y)))
    (φGY : ProjectiveResolution.Hom (G.mapProjectiveResolution PY) QGY (𝟙 (G.obj Y)))
    (τ : F ⟶ G) {f : X ⟶ Y}
    (aF : ProjectiveResolution.Hom QFX QFY (F.map f))
    (aG : ProjectiveResolution.Hom QGX QGY (G.map f))
    (p q t : ℕ) (h : p + q = t)
    (ξ : Ext.{w} (G.obj Y) M p) (β : Ext.{w} M N q) :
    chainExtAction QFX QFY aF.hom N t
        (chainExtAction QFY QGY (coefficientConjugateHom PY QFY QGY ψFY φGY τ).hom N t
          (ξ.comp β h)) =
      (chainExtAction QFX QGX (coefficientConjugateHom PX QFX QGX ψFX φGX τ).hom M p
        (chainExtAction QGX QGY aG.hom M p ξ)).comp β h := by
  rw [coefficientConjugateFamilyNaturality_chainExtAction]
  rw [chainExtAction_product, chainExtAction_product]

end CategoryTheory.ProjectiveResolution
