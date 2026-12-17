/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtConjugation

/-!
# Coherence of coefficient-isomorphism Ext comparisons

Let $F,G:\mathcal C\to\mathcal D$ be additive homology- and projective-preserving
functors between abelian categories. Given actual projective comparison models at $X$,
the maps of a coefficient isomorphism $e:F\cong G$ induce an additive equivalence
$\mathcal E_e:\operatorname{Ext}^n(G(X),M)\cong\operatorname{Ext}^n(F(X),M)$.
Its forward and inverse characteristics are precomposition by $e_X$ and $e_X^{-1}$.

Consequently these equivalences compose contravariantly, agree under every given-model
change, and retain arbitrary target maps and right Yoneda products. Their representatives
are the original augmented maps, including both directions of each homotopy equivalence.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))
variable (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
variable (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
variable (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
variable (M : D) (n : ℕ)

/-- **The forward characteristic.** For actual supplied projective coefficient models
and an isomorphism $e:F\cong G$, the constructed Ext equivalence sends
$\xi\in\operatorname{Ext}^n(G(X),M)$ to $e_X^*\xi$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_apply (e : F ≅ G) (ξ : Ext.{w} (G.obj X) M n) :
    coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ =
      (Ext.mk₀ (e.hom.app X)).comp ξ (zero_add n) :=
  chainExtAction_of_hom QF QG (coefficientConjugateHom P QF QG ψF φG e.hom) n ξ

/-- **The inverse characteristic.** For actual supplied projective coefficient models
and an isomorphism $e:F\cong G$, the inverse Ext equivalence is precomposition by
$e_X^{-1}$ on $\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_symm_apply (e : F ≅ G)
    (ξ : Ext.{w} (F.obj X) M n) :
    (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e).symm ξ =
      (Ext.mk₀ (e.inv.app X)).comp ξ (zero_add n) :=
  chainExtAction_of_hom QG QF (coefficientConjugateHom P QG QF ψG φF e.inv) n ξ

/-- **Inverting a coefficient isomorphism.** For actual supplied projective models,
the Ext comparison constructed from $e^{-1}:G\cong F$ is the inverse of the comparison
constructed from $e:F\cong G$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_symm (e : F ≅ G) :
    coefficientNatIsoExtEquiv P QG QF ψG φG ψF φF M n e.symm =
      (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e).symm := by
  ext ξ
  rfl

/-- **Independence of supplied models.** For $e:F\cong G$ between additive homology-
and projective-preserving coefficient functors, changing the given source resolution
and both actual coefficient comparison models retains the same additive Ext equivalence.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_model_independent
    (P' : ProjectiveResolution X)
    (QF' : ProjectiveResolution (F.obj X)) (QG' : ProjectiveResolution (G.obj X))
    (ψF' : ProjectiveResolution.Hom QF' (F.mapProjectiveResolution P') (𝟙 (F.obj X)))
    (φF' : ProjectiveResolution.Hom (F.mapProjectiveResolution P') QF' (𝟙 (F.obj X)))
    (ψG' : ProjectiveResolution.Hom QG' (G.mapProjectiveResolution P') (𝟙 (G.obj X)))
    (φG' : ProjectiveResolution.Hom (G.mapProjectiveResolution P') QG' (𝟙 (G.obj X)))
    (e : F ≅ G) :
    coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e =
      coefficientNatIsoExtEquiv P' QF' QG' ψF' φF' ψG' φG' M n e := by
  ext ξ
  rw [coefficientNatIsoExtEquiv_apply, coefficientNatIsoExtEquiv_apply]

variable {H : C ⥤ D} [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]

/-- **Contravariant composition.** For $e:F\cong G$, $d:G\cong H$ between additive
homology- and projective-preserving coefficient functors and actual supplied models,
$\mathcal E_{de}=\mathcal E_e\mathcal E_d$ on every Ext degree and target.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_trans
    (QH : ProjectiveResolution (H.obj X))
    (ψH : ProjectiveResolution.Hom QH (H.mapProjectiveResolution P) (𝟙 (H.obj X)))
    (φH : ProjectiveResolution.Hom (H.mapProjectiveResolution P) QH (𝟙 (H.obj X)))
    (e : F ≅ G) (d : G ≅ H) :
    coefficientNatIsoExtEquiv P QF QH ψF φF ψH φH M n (e ≪≫ d) =
      (coefficientNatIsoExtEquiv P QG QH ψG φG ψH φH M n d).trans
        (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e) := by
  ext ξ
  change coefficientNatIsoExtEquiv P QF QH ψF φF ψH φH M n (e ≪≫ d) ξ =
    coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e
      (coefficientNatIsoExtEquiv P QG QH ψG φG ψH φH M n d ξ)
  rw [coefficientNatIsoExtEquiv_apply, coefficientNatIsoExtEquiv_apply,
    coefficientNatIsoExtEquiv_apply]
  change (Ext.mk₀ (e.hom.app X ≫ d.hom.app X)).comp ξ (zero_add n) =
    (Ext.mk₀ (e.hom.app X)).comp ((Ext.mk₀ (d.hom.app X)).comp ξ (zero_add n)) (zero_add n)
  exact (Ext.mk₀_comp_mk₀_assoc (e.hom.app X) (d.hom.app X) ξ).symm

/-- **Right Yoneda compatibility.** For $e:F\cong G$ between additive homology- and
projective-preserving coefficient functors and actual supplied models,
$\mathcal E_e(\xi\beta)=\mathcal E_e(\xi)\beta$ for arbitrary compatible Ext degrees.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_product (e : F ≅ G) {N : D}
    (p q t : ℕ) (h : p + q = t) (ξ : Ext.{w} (G.obj X) M p) (β : Ext.{w} M N q) :
    coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG N t e (ξ.comp β h) =
      (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M p e ξ).comp β h :=
  chainExtAction_product QF QG
    (coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e).hom p q t h ξ β

/-- **The identity coefficient comparison.** For two actual supplied projective
models of $F(X)$, the coefficient identity gives the identity additive equivalence
of $\operatorname{Ext}^n(F(X),M)$, independently of the comparison representatives.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_refl
    (Q' : ProjectiveResolution (F.obj X))
    (ψ' : ProjectiveResolution.Hom Q' (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φ' : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q' (𝟙 (F.obj X))) :
    coefficientNatIsoExtEquiv P QF Q' ψF φF ψ' φ' M n (Iso.refl F) =
      AddEquiv.refl (Ext.{w} (F.obj X) M n) := by
  ext ξ
  change coefficientNatIsoExtEquiv P QF Q' ψF φF ψ' φ' M n (Iso.refl F) ξ = ξ
  rw [coefficientNatIsoExtEquiv_apply]
  exact Ext.mk₀_id_comp ξ

end CategoryTheory.ProjectiveResolution
