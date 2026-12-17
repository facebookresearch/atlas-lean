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
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Target-linear coefficient-isomorphism transport

For additive homology- and projective-preserving coefficient functors $F,G$ between
abelian categories, an isomorphism $e:F\cong G$ and actual augmented projective models
give an Ext equivalence $\mathcal E_e$. This equivalence is linear over the existing
target endomorphism ring $\operatorname{End}(M)$ in every degree.

Its original comparison maps conjugate the target-linear source-coefficient operators
by $\mathcal E_e$. Conjugation retains every power, and composition of coefficient
isomorphisms gives the corresponding contravariant composition of linear equivalences.
All maps are computed from the original augmented comparisons.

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

/-- **The actual target-linear Ext equivalence.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For given projective coefficient
models and $e:F\cong G$, the original forward and reverse comparison maps give an
$\operatorname{End}(M)$-linear equivalence from $\operatorname{Ext}^n(G(X),M)$ to
$\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
def coefficientNatIsoExtTargetLinearEquiv (e : F ≅ G) :
    Ext.{w} (G.obj X) M n ≃ₗ[End M] Ext.{w} (F.obj X) M n :=
  (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e).toLinearEquiv (fun b ξ => by
    rw [Ext.smul_end_def, Ext.smul_end_def]
    exact coefficientNatIsoExtEquiv_target P QF QG ψF φF ψG φG e ξ b.asHom)

/-- **The original forward value.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
The target-linear equivalence of an actual
coefficient isomorphism on supplied projective models has the same Ext values as
the original augmented-comparison additive equivalence.

Source: derived here.
-/
@[simp] theorem coefficientNatIsoExtTargetLinearEquiv_apply (e : F ≅ G)
    (ξ : Ext.{w} (G.obj X) M n) :
    coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e ξ =
      coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e ξ := rfl

/-- **The original reverse value.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
The inverse target-linear coefficient comparison
on actual supplied projective models is the inverse of the original augmented-map
additive Ext equivalence.

Source: derived here.
-/
@[simp] theorem coefficientNatIsoExtTargetLinearEquiv_symm_apply (e : F ≅ G)
    (ξ : Ext.{w} (F.obj X) M n) :
    (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e).symm ξ =
      (coefficientNatIsoExtEquiv P QF QG ψF φF ψG φG M n e).symm ξ := rfl

/-- **Target-linear coefficient conjugation.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For actual supplied projective models,
$e:F\cong G$ and $a\in\operatorname{End}(F)$, the original source operator for $a$ is
the conjugate, by $\mathcal E_e$, of the source operator for $eae^{-1}$ on $G$.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_conjugation (e : F ≅ G) (a : End F) :
    coefficientSourceExtTargetLinear P QF ψF φF M n (MulOpposite.op a) =
      (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e).conjRingEquiv
        (coefficientSourceExtTargetLinear P QG ψG φG M n (MulOpposite.op (e.conj a))) := by
  ext ξ
  let E := coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e
  change coefficientSourceExtAction P QF ψF φF M n (MulOpposite.op a) ξ =
    E (coefficientSourceExtAction P QG ψG φG M n (MulOpposite.op (e.conj a)) (E.symm ξ))
  have h := coefficientNatIsoExtEquiv_conjugation P QF QG ψF φF ψG φG M n e a (E.symm ξ)
  change coefficientSourceExtAction P QF ψF φF M n (MulOpposite.op a) (E (E.symm ξ)) =
    E (coefficientSourceExtAction P QG ψG φG M n (MulOpposite.op (e.conj a)) (E.symm ξ)) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- **Powers under target-linear coefficient conjugation.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For actual supplied
projective models and $e:F\cong G$, conjugation of the source-coefficient operators
retains every natural power in the target-linear endomorphism rings of Ext.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_conjugation_pow (e : F ≅ G)
    (a : End F) (j : ℕ) :
    (coefficientSourceExtTargetLinear P QF ψF φF M n (MulOpposite.op a)) ^ j =
      (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e).conjRingEquiv
        ((coefficientSourceExtTargetLinear P QG ψG φG M n (MulOpposite.op (e.conj a))) ^ j) := by
  rw [coefficientNatIsoExtTargetLinearEquiv_conjugation]
  let χ := (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e).conjRingEquiv
  exact (χ.map_pow _ j).symm

variable {H : C ⥤ D} [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]

/-- **Contravariant linear composition.**
Let $F,G:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with
given augmented projective comparison maps.
For coefficient isomorphisms $e:F\cong G$
and $d:G\cong H$ and actual supplied projective models, the target-linear comparison
for $de$ is the composite of the target-linear comparisons for $d$ and $e$.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_trans
    (QH : ProjectiveResolution (H.obj X))
    (ψH : ProjectiveResolution.Hom QH (H.mapProjectiveResolution P) (𝟙 (H.obj X)))
    (φH : ProjectiveResolution.Hom (H.mapProjectiveResolution P) QH (𝟙 (H.obj X)))
    (e : F ≅ G) (d : G ≅ H) :
    coefficientNatIsoExtTargetLinearEquiv P QF QH ψF φF ψH φH M n (e ≪≫ d) =
      (coefficientNatIsoExtTargetLinearEquiv P QG QH ψG φG ψH φH M n d).trans
        (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e) := by
  ext ξ
  exact congrArg (fun E : Ext.{w} (H.obj X) M n ≃+ Ext.{w} (F.obj X) M n => E ξ)
    (coefficientNatIsoExtEquiv_trans P QF QG ψF φF ψG φG M n QH ψH φH e d)

end CategoryTheory.ProjectiveResolution
