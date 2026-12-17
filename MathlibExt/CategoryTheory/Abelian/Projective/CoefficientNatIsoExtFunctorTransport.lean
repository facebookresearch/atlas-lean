/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtCoherence
public import
  MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyFunctorTransport

/-!
# Further coefficient transport of the actual Ext comparison

Let $F,G:\mathcal C\to\mathcal D$ and $H:\mathcal D\to\mathcal E$ be additive functors
preserving homology and projective objects between abelian categories, with $H$ exact.
For a coefficient isomorphism $e:F\cong G$, actual supplied projective models give
an additive Ext equivalence $\mathcal E_e$. Its map under $H$ is the equivalence for
the actual whiskered isomorphism $H(e):HF\cong HG$ on the original mapped models.

Both comparison maps are retained: the forward square uses the given augmented map
over $e_X$, and the inverse square uses the given map over $e_X^{-1}$. The same
transport law preserves target morphisms and arbitrary right Yoneda products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w w' u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w'} E]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable (H : D ⥤ E) [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))
variable (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
variable (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
variable (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
variable {M N : D}

/-- **Forward coefficient transport.** For an exact additive coefficient functor $H$
preserving projectives, an isomorphism $e:F\cong G$ and actual supplied models,
$H_*(\mathcal E_e\xi)=\mathcal E_{H(e)}(H_*\xi)$ on every Ext degree and target.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_mapExactFunctor (e : F ≅ G) (n : ℕ)
    (ξ : Ext.{w} (G.obj X) M n) :
    (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ).mapExactFunctor H =
      coefficientNatIsoExtEquiv P (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) n (Functor.isoWhiskerRight e H) (ξ.mapExactFunctor H) :=
  coefficientCompositeConjugate_chainExtAction H P QF QG ψF φG e.hom n ξ

/-- **Inverse coefficient transport.** For an exact additive coefficient functor $H$
preserving projectives and actual supplied models, the inverse comparison of
$e:F\cong G$ also commutes with the map on Ext induced by $H$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_symm_mapExactFunctor (e : F ≅ G) (n : ℕ)
    (ξ : Ext.{w} (F.obj X) M n) :
    ((coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e).symm ξ).mapExactFunctor H =
      (coefficientNatIsoExtEquiv P (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) n (Functor.isoWhiskerRight e H)).symm (ξ.mapExactFunctor H) :=
  coefficientCompositeConjugate_chainExtAction H P QG QF ψG φF e.inv n ξ

/-- **Target maps under further coefficient transport.** For actual supplied models
and $e:F\cong G$, an exact additive projective-preserving functor $H$ retains the
comparison equivalence together with every target morphism $f:M\to N$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_map_target (e : F ≅ G) (n : ℕ)
    (ξ : Ext.{w} (G.obj X) M n) (f : M ⟶ N) :
    (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG N n e
        (ξ.comp (Ext.mk₀ f) (add_zero n))).mapExactFunctor H =
      (coefficientNatIsoExtEquiv P (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) n (Functor.isoWhiskerRight e H) (ξ.mapExactFunctor H)).comp
        (Ext.mk₀ (H.map f)) (add_zero n) := by
  rw [coefficientNatIsoExtEquiv_target, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, coefficientNatIsoExtEquiv_mapExactFunctor]

/-- **Yoneda products under further coefficient transport.** For actual supplied
projective models and $e:F\cong G$, an exact additive projective-preserving functor
$H$ retains the comparison equivalence together with every compatible right Ext factor.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_map_product (e : F ≅ G)
    (p q t : ℕ) (h : p + q = t) (ξ : Ext.{w} (G.obj X) M p) (β : Ext.{w} M N q) :
    (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG N t e (ξ.comp β h)).mapExactFunctor H =
      (coefficientNatIsoExtEquiv P (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) p (Functor.isoWhiskerRight e H) (ξ.mapExactFunctor H)).comp
        (β.mapExactFunctor H) h := by
  rw [coefficientNatIsoExtEquiv_product, Ext.mapExactFunctor_comp,
    coefficientNatIsoExtEquiv_mapExactFunctor]

end CategoryTheory.ProjectiveResolution
