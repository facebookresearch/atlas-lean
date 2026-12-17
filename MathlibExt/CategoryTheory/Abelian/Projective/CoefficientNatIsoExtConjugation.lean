/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtAction
public import MathlibExt.CategoryTheory.Abelian.Projective.GivenIsoResolutionHomotopyEquiv
public import Mathlib.CategoryTheory.Conj

/-!
# Coefficient-isomorphism conjugation on actual Ext models

Let $F,G$ be additive homology- and projective-preserving functors between abelian
categories and $e:F\cong G$ an isomorphism of coefficient functors. Actual augmented
comparison maps give chain representatives $\kappa_e$ and $\kappa_{e^{-1}}$ on supplied
projective models of $F(X)$ and $G(X)$. Their original maps construct a homotopy
equivalence and an additive equivalence of the corresponding Ext groups.

For a coefficient endomorphism $a$ of $F$, categorical conjugation gives $eae^{-1}$
on $G$. The actual augmented chain maps have a conjugation homotopy. Consequently
the Ext equivalence intertwines their source-End actions, in every degree and target.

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

/-- For projective coefficient models and $e:F\cong G$, the actual maps
$\kappa_e=\phi_G e_P\psi_F$ and $\kappa_{e^{-1}}=\phi_F e_P^{-1}\psi_G$
construct a homotopy equivalence with both original chain representatives retained.

Source: derived here.
-/
def coefficientNatIsoComparisonEquiv (e : F ≅ G) :
    HomotopyEquiv QF.complex QG.complex :=
  givenIsoResolutionHomotopyEquiv QF QG (e.app X)
    (coefficientConjugateHom P QF QG ψF φG e.hom)
    (coefficientConjugateHom P QG QF ψG φF e.inv)

variable (M : D) (n : ℕ)

/-- For supplied projective coefficient models and $e:F\cong G$, the two actual
augmented chain maps induce an additive equivalence
$\operatorname{Ext}^n(G(X),M)\cong\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
def coefficientNatIsoExtEquiv (e : F ≅ G) :
    Ext.{w} (G.obj X) M n ≃+ Ext.{w} (F.obj X) M n where
  toFun := chainExtAction QF QG (coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e).hom M n
  invFun := chainExtAction QG QF (coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e).inv M n
  left_inv ξ := by
    let h := coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e
    change chainExtAction QG QF h.inv M n (chainExtAction QF QG h.hom M n ξ) = ξ
    rw [← chainExtAction_comp]
    exact (chainExtAction_homotopy QG QG h.homotopyInvHomId n ξ).trans
      (chainExtAction_id QG n ξ)
  right_inv ξ := by
    let h := coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e
    change chainExtAction QF QG h.hom M n (chainExtAction QG QF h.inv M n ξ) = ξ
    rw [← chainExtAction_comp]
    exact (chainExtAction_homotopy QF QF h.homotopyHomInvId n ξ).trans
      (chainExtAction_id QF n ξ)
  map_add' ξ η := (chainExtAction QF QG
    (coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e).hom M n).map_add ξ η

/-- For supplied projective coefficient models, $e:F\cong G$, and
$a\in\operatorname{End}(F)$, the literal coefficient maps satisfy the homotopy
$\kappa_e\kappa_a\simeq\kappa_{eae^{-1}}\kappa_e$.

Source: derived here.
-/
def coefficientNatIsoConjugationHomotopy (e : F ≅ G) (a : End F) :
    Homotopy
      ((coefficientConjugateHom P QF QF ψF φF a.asHom).hom ≫
        (coefficientConjugateHom P QF QG ψF φG e.hom).hom)
      ((coefficientConjugateHom P QF QG ψF φG e.hom).hom ≫
        (coefficientConjugateHom P QG QG ψG φG (e.conj a).asHom).hom) := by
  have hc : a.asHom ≫ e.hom = e.hom ≫ (e.conj a).asHom := by
    rw [Iso.conj_apply_asHom, Iso.hom_inv_id_assoc]
  have hx : a.asHom.app X ≫ e.hom.app X =
      e.hom.app X ≫ (e.conj a).asHom.app X := congrArg (fun τ : F ⟶ G => τ.app X) hc
  let κa := coefficientConjugateHom P QF QF ψF φF a.asHom
  let κe := coefficientConjugateHom P QF QG ψF φG e.hom
  let κb := coefficientConjugateHom P QG QG ψG φG (e.conj a).asHom
  let left := κa.comp κe
  let right := (κe.comp κb).cast hx.symm
  exact liftHomotopy _ left.hom right.hom left.hom_comp_π right.hom_comp_π

/-- For actual projective comparison models and $e:F\cong G$, the induced additive
Ext equivalence intertwines source coefficient actions by $a\in\operatorname{End}(F)$
and its conjugate $eae^{-1}$ on $G$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_conjugation (e : F ≅ G) (a : End F)
    (ξ : Ext.{w} (G.obj X) M n) :
    coefficientSourceExtAction P QF ψF φF M n (MulOpposite.op a)
        (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ) =
      coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e
        (coefficientSourceExtAction P QG ψG φG M n (MulOpposite.op (e.conj a)) ξ) := by
  change chainExtAction QF QF (coefficientConjugateHom P QF QF ψF φF a.asHom).hom M n
      (chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG e.hom).hom M n ξ) =
    chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG e.hom).hom M n
      (chainExtAction QG QG (coefficientConjugateHom P QG QG ψG φG (e.conj a).asHom).hom M n ξ)
  rw [← chainExtAction_comp, ← chainExtAction_comp]
  exact chainExtAction_homotopy QF QG
    (coefficientNatIsoConjugationHomotopy P QF QG ψF φF ψG φG e a) n ξ

/-- For actual projective coefficient comparison models and $e:F\cong G$, the
additive Ext equivalence intertwines every power of a source coefficient
endomorphism with the same power of its conjugate on $G$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_conjugation_pow (e : F ≅ G) (a : End F) (k : ℕ)
    (ξ : Ext.{w} (G.obj X) M n) :
    coefficientSourceExtAction P QF ψF φF M n (MulOpposite.op (a ^ k))
        (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ) =
      coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e
        (coefficientSourceExtAction P QG ψG φG M n
          (MulOpposite.op ((e.conj a) ^ k)) ξ) := by
  simpa only [Iso.conj_pow] using
    coefficientNatIsoExtEquiv_conjugation P QF QG ψF φF ψG φG M n e (a ^ k) ξ

variable {M} {N : D}

/-- The actual additive Ext equivalence of a coefficient isomorphism on supplied
projective models commutes with every target map $f:M\to N$.

Source: derived here.
-/
theorem coefficientNatIsoExtEquiv_target (e : F ≅ G)
    (ξ : Ext.{w} (G.obj X) M n) (f : M ⟶ N) :
    coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG N n e
        (ξ.comp (Ext.mk₀ f) (add_zero n)) =
      (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ).comp
        (Ext.mk₀ f) (add_zero n) :=
  chainExtAction_coefficient QF QG
    (coefficientNatIsoComparisonEquiv P QF QG ψF φF ψG φG e).hom n ξ f

end CategoryTheory.ProjectiveResolution
