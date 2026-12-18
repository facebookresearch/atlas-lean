/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelCoefficientCoherence
public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests

/-!
# Nonzero positive Ext classes in actual injective models over the mod-four ring

The original short exact sequence has middle module $\mathbb Z/4$, endpoints
$\mathbb Z/2$, inclusion $1\mapsto2$ and quotient reduction. Its published native
Yoneda powers give nonzero classes in every positive degree. A native cocycle
representing each class can be chosen in any supplied injective resolution.
Actual augmentation-compatible maps then read as the native exact-functor Ext map,
and arbitrary scalar-two and scalar-three coefficient squares remain literal.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex CategoryTheory.InjectiveResolution

namespace MathlibExtTest.ModFourInjectiveModelExactFunctor

open MathlibExtTest.ModFourAllPositiveExt

variable (I : InjectiveResolution M)

/-- **An actual injective model contains a cocycle for each original positive class.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with quotient action, $P=R$, and
$S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$ and $p$ reduction.
Let $e_1=[S]$ and $e_{r+2}=[S];e_{r+1}$. For $n\in\mathbb N$ and any actual
injective resolution $I$ of $M$, the native class reader admits
$z\in Z^{n+1}\operatorname{Hom}(M[0],I)$ with $\mu_I[z]=e_{n+1}$.

Source: derived here. -/
lemma exists_positive_cocycle (n : ℕ) :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj M)
        I.cochainComplex ((n + 1 : ℕ) : ℤ),
      I.extEquivCohomologyClass.symm (.mk z) = higherExtClass n := by
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective
    (I.extEquivCohomologyClass (higherExtClass n))
  refine ⟨z, ?_⟩
  rw [hz, Equiv.symm_apply_apply]

/-- **A fixed actual cocycle represents the original class in its chosen resolution.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, the short exact
$S=(M\xrightarrow{1\mapsto2}R\xrightarrow{\rho}M)$ defines
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. Given an actual injective resolution $I$ of $M$
and $n\in\mathbb N$, choose $z_{I,n}\in Z^{n+1}\operatorname{Hom}(M[0],I)$
from the proved nonempty fiber $\mu_I[z]=e_{n+1}$.

Source: derived here. -/
def positiveCocycle (n : ℕ) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj M)
      I.cochainComplex ((n + 1 : ℕ) : ℤ) :=
  (exists_positive_cocycle I n).choose

/-- **The chosen cocycle has the original, nonzero native Ext readout.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, actual injective
resolution $I$ of $M$ and $n\in\mathbb N$, let $z_{I,n}$ be the chosen native
cocycle representing $e_{n+1}$, where $e_1=[M\xrightarrow{1\mapsto2}R\to M]$
and $e_{r+2}=e_1;e_{r+1}$. Then $\mu_I[z_{I,n}]=e_{n+1}$.

Source: derived here. -/
lemma positiveCocycle_readout (n : ℕ) :
    I.extEquivCohomologyClass.symm (.mk (positiveCocycle I n)) = higherExtClass n :=
  (exists_positive_cocycle I n).choose_spec

/-- **The chosen positive cocycle class is nonzero in every actual injective model.**
Fix $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolution
$I$ of $M$, and $n\in\mathbb N$. The native class $[z_{I,n}]$ reads as the
nonzero Yoneda power $e_{n+1}$ of $M\xrightarrow{1\mapsto2}R\to M$; hence
$[z_{I,n}]\ne0$ in $H^{n+1}\operatorname{Hom}(M[0],I)$.

Source: derived here. -/
lemma positiveCocycle_class_ne_zero (n : ℕ) :
    CohomologyClass.mk (positiveCocycle I n) ≠ 0 := by
  intro h
  apply higherExtClass_ne_zero n
  rw [← positiveCocycle_readout I n, h,
    I.extEquivCohomologyClass_symm_zero]

/-- **Integer scalar two kills the original positive class in an actual injective model.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolution
$I$ of $M$ and $n\in\mathbb N$, let $z_{I,n}$ represent the nonzero Yoneda power
of $M\xrightarrow{1\mapsto2}R\to M$. Then $2[z_{I,n}]=0$ in the native
cohomology class group, where $2\in\mathbb Z$ acts additively.

Source: derived here. -/
lemma two_positiveCocycle_class (n : ℕ) :
    (2 : ℤ) • CohomologyClass.mk (positiveCocycle I n) = 0 := by
  apply I.extAddEquivCohomologyClass.symm.injective
  rw [AddEquiv.map_zsmul, AddEquiv.map_zero]
  change (2 : ℤ) • I.extEquivCohomologyClass.symm
    (.mk (positiveCocycle I n)) = 0
  exact two_ext_eq_zero _ _

/-- **Integer scalar three fixes the same nonzero class in an actual injective model.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolution
$I$ of $M$ and $n\in\mathbb N$, the chosen class $[z_{I,n}]$ represents the
nonzero Yoneda power of $M\xrightarrow{1\mapsto2}R\to M$ and satisfies
$3[z_{I,n}]=[z_{I,n}]$, with the integer additive action.

Source: derived here. -/
lemma three_positiveCocycle_class (n : ℕ) :
    (3 : ℤ) • CohomologyClass.mk (positiveCocycle I n) =
      CohomologyClass.mk (positiveCocycle I n) := by
  apply I.extAddEquivCohomologyClass.symm.injective
  rw [AddEquiv.map_zsmul]
  exact three_ext_eq_self _ _

universe uD vD wD tD

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]

attribute [local instance] HasDerivedCategory.standard

/-- **A literal mapped injective cocycle reads as the exact image of a positive class.**
Fix $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolution
$I$ of $M$, $n\in\mathbb N$, and exact additive $\Phi:C\to D$ into an abelian
category with independent Hom, Ext and derived worlds. Let $J$ resolve $\Phi M$
and $u:\Phi_{\mathrm{HC}}I\to J$ satisfy
$\Phi\iota_I;u=\chi_M;\iota_J$. Then
$\mu_J[(\chi_M^{-1})^*(\Phi_*z_{I,n});u]=\operatorname{Ext}(\Phi)e_{n+1}$,
where $e_1=[M\xrightarrow{1\mapsto2}R\to M]$ and $e_{r+2}=e_1;e_{r+1}$.

Source: derived here. -/
lemma mapped_positiveCocycle_readout (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (J : InjectiveResolution (Φ.obj M))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app M ≫ J.ι') (n : ℕ) :
    J.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Φ I J u (positiveCocycle I n))) =
      (higherExtClass n).mapExactFunctor Φ := by
  dsimp only [exactFunctorModelCocycle]
  rw [← extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu,
    positiveCocycle_readout]

/-- **Noninvertible scalar coefficients act through the actual positive model-reader square.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action and $I$ an actual
injective resolution of $M$. Fix $n\in\mathbb N$, exact additive
$\Phi,\Psi:C\to D$, and any $\tau:\Phi\to\Psi$ into an abelian category with
independent worlds. Let $J_\Phi,J_\Psi$ and $u,v$ satisfy their literal augmentation
equations. If $a_\Phi=\mu_{J_\Phi}[(\chi_{\Phi,M}^{-1})^*(\Phi_*z_{I,n});u]$
and similarly $a_\Psi$, then $a_\Phi;\operatorname{Ext}^0(\tau_M)
=\operatorname{Ext}^0(\tau_M);a_\Psi$. The original class is nonzero in every
positive degree; the coefficient transformation need not be invertible.

Source: derived here. -/
lemma positiveCocycle_coefficient_square {Φ Ψ : C ⥤ D}
    [Φ.Additive] [Ψ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (τ : Φ ⟶ Ψ)
    (JΦ : InjectiveResolution (Φ.obj M)) (JΨ : InjectiveResolution (Ψ.obj M))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΦ.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΨ.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app M ≫ JΦ.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app M ≫ JΨ.ι') (n : ℕ) :
    (JΦ.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Φ I JΦ u (positiveCocycle I n)))).comp
        (Ext.mk₀ (τ.app M)) (add_zero (n + 1)) =
      (Ext.mk₀ (τ.app M)).comp
        (JΨ.extEquivCohomologyClass.symm
          (.mk (exactFunctorModelCocycle Ψ I JΨ v (positiveCocycle I n))))
        (zero_add (n + 1)) :=
  exactFunctorModelCocycle_coefficient_square τ I JΦ JΨ u v hu hv (positiveCocycle I n)

end MathlibExtTest.ModFourInjectiveModelExactFunctor
