/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelRectangles
public import MathlibExtTest.CategoryTheory.Abelian.ModFourInjectiveModelExactFunctorTests
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison

/-!
# Chosen native coefficient maps in nonzero positive injective-model Ext classes

The native comparison of injective resolutions lifts the actual endomorphisms
$2\,\mathrm{id}$ and $3\,\mathrm{id}$ of the quotient module $\mathbb Z/2$ over
$\mathbb Z/4$. Integer two kills this target and integer three is its identity.
The actual comparison chain maps therefore act by zero and identity on the native
positive cocycle classes. The classes are independently nonzero in every degree.
No strict identity or composition law for the chosen comparison maps is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex CategoryTheory.InjectiveResolution

namespace MathlibExtTest.ModFourChosenModelCoefficient

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourInjectiveModelExactFunctor

attribute [local instance] HasDerivedCategory.standard

variable (I J : InjectiveResolution M)

/-- **The chosen actual target comparison is a native augmentation-compatible model map.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, and $I,J$ be actual
injective resolutions of $M$. For $b:M\to M$, take the native resolution comparison
$\operatorname{descHom}(b,I,J)$ and its integer-extended map $v_b:I\to J$.
It satisfies the original augmentation equation $\iota_I;v_b=b[0];\iota_J$.

Source: derived here. -/
lemma chosenModelMap_augmentation (b : M ⟶ M) :
    I.ι' ≫ (InjectiveResolution.descHom b I J).hom' =
      (CochainComplex.singleFunctor C 0).map b ≫ J.ι' :=
  (InjectiveResolution.descHom b I J).ι'_comp_hom'

/-- **The original target endomorphism given by integer two is zero.**
Fix $R=\mathbb Z/4$ and $M=\mathbb Z/2$ with its actual quotient action.
The integer additive scalar gives $(2:\mathbb Z)\,\mathrm{id}_M=0$ as an
actual morphism in $\operatorname{ModuleCat}_R$.

Source: derived here. -/
lemma two_identity_zero : (2 : ℤ) • (𝟙 M) = 0 := by
  ext m
  change (2 : ℤ) • m = (0 : M₀)
  have hm : (2 : M₀) = 0 := by decide
  rw [two_smul, ← two_mul, hm, zero_mul]

/-- **The actual target endomorphism given by integer three is the identity.**
Fix $R=\mathbb Z/4$ and quotient module $M=\mathbb Z/2$. The integer additive
scalar obeys $(3:\mathbb Z)\,\mathrm{id}_M=\mathrm{id}_M$, using the proved
zero value of integer two on this same actual target.

Source: derived here. -/
lemma three_identity_self : (3 : ℤ) • (𝟙 M) = 𝟙 M := by
  have h : (3 : ℤ) = 1 + 2 := rfl
  rw [h, add_smul, one_smul, two_identity_zero, add_zero]

/-- **The chosen native comparison reads as actual target coefficient action.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual resolutions $I,J$,
$b:M\to M$ and $n\in\mathbb N$, let $z_{I,n}$ be the native cocycle representing
the nonzero original Yoneda power $e_{n+1}$, with $e_1=[M\xrightarrow{1\mapsto2}R\to M]$
and $e_{r+2}=e_1;e_{r+1}$. Then
$\mu_J[z_{I,n};v_b]=e_{n+1};\operatorname{Ext}^0(b)$, where $v_b$ is the actual
integer-extended native comparison between these supplied resolutions.

Source: derived here. -/
lemma chosenModelMap_positive_readout (b : M ⟶ M) (n : ℕ) :
    J.extEquivCohomologyClass.symm
        (.mk ((positiveCocycle I n).postcomp (InjectiveResolution.descHom b I J).hom')) =
      (higherExtClass n).comp (Ext.mk₀ b) (add_zero (n + 1)) := by
  rw [injectiveReader_target_postcomp I J b (InjectiveResolution.descHom b I J).hom'
    (chosenModelMap_augmentation I J b), positiveCocycle_readout]

/-- **The actual chosen scalar-two model map kills each original positive cocycle class.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolutions
$I,J$ and $n\in\mathbb N$, let $z_{I,n}$ represent the nonzero Yoneda power of
$M\xrightarrow{1\mapsto2}R\to M$. The native chosen comparison $v_2:I\to J$
over $(2:\mathbb Z)\,\mathrm{id}_M$ satisfies $[z_{I,n};v_2]=0$ in the native
cohomology-class group, even though $[z_{I,n}]\ne0$.

Source: derived here. -/
lemma chosenTwoModelMap_positive_class_zero (n : ℕ) :
    CohomologyClass.mk ((positiveCocycle I n).postcomp
      (InjectiveResolution.descHom ((2 : ℤ) • (𝟙 M)) I J).hom') = 0 := by
  apply J.extAddEquivCohomologyClass.symm.injective
  rw [AddEquiv.map_zero]
  change J.extEquivCohomologyClass.symm
    (.mk ((positiveCocycle I n).postcomp
      (InjectiveResolution.descHom ((2 : ℤ) • (𝟙 M)) I J).hom')) = 0
  rw [chosenModelMap_positive_readout, two_identity_zero, Ext.mk₀_zero, Ext.comp_zero]

/-- **The actual chosen scalar-three model map retains the nonzero positive Ext readout.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual resolutions $I,J$
and $n\in\mathbb N$, let $z_{I,n}$ represent $e_{n+1}$ with
$e_1=[M\xrightarrow{1\mapsto2}R\to M]$ and $e_{r+2}=e_1;e_{r+1}$.
The native chosen comparison $v_3$ over $(3:\mathbb Z)\,\mathrm{id}_M$ satisfies
$\mu_J[z_{I,n};v_3]=e_{n+1}\ne0$; no strict identity of the chosen chain map is used.

Source: derived here. -/
lemma chosenThreeModelMap_positive_readout (n : ℕ) :
    J.extEquivCohomologyClass.symm
        (.mk ((positiveCocycle I n).postcomp
          (InjectiveResolution.descHom ((3 : ℤ) • (𝟙 M)) I J).hom')) =
      higherExtClass n := by
  rw [chosenModelMap_positive_readout, three_identity_self, Ext.comp_mk₀_id]

/-- **The actual chosen scalar-three image is nonzero in every positive model degree.**
Fix $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective resolutions
$I,J$, and $n\in\mathbb N$. The native chosen comparison over integer three has
original class readout $e_{n+1}$, the nonzero Yoneda power of
$M\xrightarrow{1\mapsto2}R\to M$. Consequently $[z_{I,n};v_3]\ne0$.

Source: derived here. -/
lemma chosenThreeModelMap_positive_class_ne_zero (n : ℕ) :
    CohomologyClass.mk ((positiveCocycle I n).postcomp
      (InjectiveResolution.descHom ((3 : ℤ) • (𝟙 M)) I J).hom') ≠ 0 := by
  intro h
  apply higherExtClass_ne_zero n
  rw [← chosenThreeModelMap_positive_readout I J n, h,
    J.extEquivCohomologyClass_symm_zero]

end MathlibExtTest.ModFourChosenModelCoefficient
