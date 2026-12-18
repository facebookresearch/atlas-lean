/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelRectangles

/-!
# Native Ext readout of the actual mapped cohomology quotient

The earned quotient maps act on cohomology classes without choosing cocycle
representatives. For actual injective models, their original Ext reader agrees
with native source and target composition and the native exact-functor Ext map.
Actual coefficient model maps give a class-level rectangle whose conclusion is
proved using the native reader rather than assumed as a compatibility premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe uC vC wC tC uD vD wD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  [HasDerivedCategory.{tC} C] {X X' Y Y' : C} {n : ℕ}

/-- **The actual source quotient map reads as native degree-zero Ext composition.**
Fix abelian $C:\mathrm{Type}\,u_C$ with Hom, Ext and derived worlds $v_C,w_C,t_C$,
$X',X,Y\in C$, $n\in\mathbb N$, an actual injective resolution $I$ of $Y$ and
$a:X'\to X$. For $x\in H^n\operatorname{Hom}(X[0],I)$, the native inverse reader
$\mu_I$ satisfies $\mu_I(a[0]^*x)=\operatorname{Ext}^0(a);\mu_I(x)$.

Source: derived here. -/
lemma quotientExt_readout_precomp (I : InjectiveResolution Y) (a : X' ⟶ X)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X)
      I.cochainComplex (n : ℤ)) :
    I.extEquivCohomologyClass.symm
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map a) x) =
      (Ext.mk₀ a).comp (I.extEquivCohomologyClass.symm x) (zero_add n) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [CohomologyClass.precompAddHom_mk]
  exact injectiveReader_source_precomp a I z

/-- **The actual target quotient map reads as native degree-zero Ext composition.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, $X,Y,Y'\in C$,
$n\in\mathbb N$, actual resolutions $I,J$ of $Y,Y'$, $b:Y\to Y'$ and
$v:I\to J$ satisfying $\iota_I;v=b[0];\iota_J$. For an original cohomology class
$x\in H^n\operatorname{Hom}(X[0],I)$, one has
$\mu_J(v_*x)=\mu_I(x);\operatorname{Ext}^0(b)$.

Source: derived here. -/
lemma quotientExt_readout_postcomp (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (hv : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X)
      I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (CohomologyClass.postcompAddHom v x) =
      (I.extEquivCohomologyClass.symm x).comp (Ext.mk₀ b) (add_zero n) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [CohomologyClass.postcompAddHom_mk]
  exact injectiveReader_target_postcomp I J b v hv z

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]

/-- **The earned mapped quotient has the original actual injective-model Ext readout.**
Fix abelian $C,D$ with independent object, Hom, Ext and derived worlds, exact
additive $\Phi:C\to D$, $X,Y\in C$, $n\in\mathbb N$, actual resolutions $I$ of
$Y$ and $J$ of $\Phi Y$, and $u:\Phi I\to J$ with
$\Phi\iota_I;u=\chi_Y;\iota_J$. For
$x\in H^n\operatorname{Hom}(X[0],I)$, the native inverse reader obeys
$\mu_J(u_*((\chi_X^{-1})^*(H^n_\Phi x)))=\operatorname{Ext}(\Phi)(\mu_I x)$.
Here $H^n_\Phi$ is earned by primitive boundary descent, not an assumed comparison.

Source: derived here. -/
lemma quotientExt_readout_mapFunctor (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X)
      I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm
        (CohomologyClass.postcompAddHom u
          (CohomologyClass.precompAddHom ((Φ.mapCochainComplexSingleFunctor 0).inv.app X)
            (CohomologyClass.mapFunctorAddHom Φ x))) =
      (I.extEquivCohomologyClass.symm x).mapExactFunctor Φ := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [CohomologyClass.mapFunctorAddHom_mk, CohomologyClass.precompAddHom_mk,
    CohomologyClass.postcompAddHom_mk, Cocycle.mapFunctor]
  exact (extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu z).symm

/-- **An actual coefficient model map gives the native cohomology-class rectangle.**
Fix abelian $C,D$ with independent worlds, exact additive $\Phi,\Psi:C\to D$
and any $\tau:\Phi\to\Psi$, $X,Y\in C$, $n\in\mathbb N$, and actual resolutions
$I,J_\Phi,J_\Psi$. Actual maps $u_\Phi,u_\Psi$ satisfy their original functor
augmentation equations, and $v:J_\Phi\to J_\Psi$ satisfies
$\iota_{J_\Phi};v=(\tau_Y)[0];\iota_{J_\Psi}$. Writing
$x_\Phi=(u_\Phi)_*((\chi_{\Phi,X}^{-1})^*H^n_\Phi x)$ and similarly $x_\Psi$,
the native quotient classes satisfy $v_*x_\Phi=(\tau_X[0])^*x_\Psi$.
No equality of class maps or Ext comparisons is assumed.

Source: derived here. -/
lemma quotientExt_coefficient_model_rectangle {Φ Ψ : C ⥤ D}
    [Φ.Additive] [Ψ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (τ : Φ ⟶ Ψ)
    (I : InjectiveResolution Y) (JΦ : InjectiveResolution (Φ.obj Y))
    (JΨ : InjectiveResolution (Ψ.obj Y))
    (uΦ : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΦ.cochainComplex)
    (uΨ : (Ψ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΨ.cochainComplex)
    (v : JΦ.cochainComplex ⟶ JΨ.cochainComplex)
    (huΦ : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ uΦ =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ JΦ.ι')
    (huΨ : (Ψ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ uΨ =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ JΨ.ι')
    (hv : JΦ.ι' ≫ v = (CochainComplex.singleFunctor D 0).map (τ.app Y) ≫ JΨ.ι')
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X)
      I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompAddHom v
        (CohomologyClass.postcompAddHom uΦ
          (CohomologyClass.precompAddHom ((Φ.mapCochainComplexSingleFunctor 0).inv.app X)
            (CohomologyClass.mapFunctorAddHom Φ x))) =
      CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map (τ.app X))
        (CohomologyClass.postcompAddHom uΨ
          (CohomologyClass.precompAddHom ((Ψ.mapCochainComplexSingleFunctor 0).inv.app X)
            (CohomologyClass.mapFunctorAddHom Ψ x))) := by
  apply JΨ.extAddEquivCohomologyClass.symm.injective
  change JΨ.extEquivCohomologyClass.symm _ = JΨ.extEquivCohomologyClass.symm _
  rw [quotientExt_readout_postcomp JΦ JΨ (τ.app Y) v hv,
    quotientExt_readout_precomp JΨ (τ.app X),
    quotientExt_readout_mapFunctor Φ I JΦ uΦ huΦ,
    quotientExt_readout_mapFunctor Ψ I JΨ uΨ huΨ]
  exact Ext.mapExactFunctor_comp_mk₀_natTransApp (I.extEquivCohomologyClass.symm x) τ

end CategoryTheory.InjectiveResolution
