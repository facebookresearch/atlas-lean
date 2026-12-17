/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaSourceCoefficients

/-!
# Original source scalar coefficients on the positive Mod Four Ext classes

Let $R=\mathbb Z/4$ and let $M=\mathbb Z/2$ carry the actual quotient $R$-module structure.
The proved self-extension $M\to R\to M$ supplies a nonzero class in every positive Ext degree.
This client uses scalar maps on the source argument of Hom and Ext, rather than the target.

The original source scalar-three map fixes each nonzero positive Ext class, while source
scalar-two kills it. The existing canonical derived-Coyoneda chart gives the same controls
on the original derived representable classes. No new comparison or injective model is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MathlibExtTest.ModFourAllPositiveExt

namespace MathlibExtTest.ModFourSourceCoefficientResolution

/-- **The actual source scalar-two map on the quotient module is zero.**
For $R=\mathbb Z/4$, reduction $\rho:R\to\mathbb Z/2$ and
$M=\operatorname{ModuleCat.of}_R(\mathbb Z/2)$ with the quotient action,
$(2:\mathbb Z)\cdot\mathrm{id}_M=0:M\to M$.

Source: derived here. -/
lemma source_two_eq_zero : (2 : ℤ) • (𝟙 M) = 0 := by
  ext m
  change (2 : ℤ) • m = 0
  have h : (2 : ℕ) • m = 0 := by
    rw [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  simpa only [two_smul] using h

/-- **The actual source scalar-three map on the quotient module is the identity.**
For $R=\mathbb Z/4$, reduction $\rho:R\to\mathbb Z/2$ and
$M=\operatorname{ModuleCat.of}_R(\mathbb Z/2)$ with the quotient action,
$(3:\mathbb Z)\cdot\mathrm{id}_M=\mathrm{id}_M$.

Source: derived here. -/
lemma source_three_eq_identity : (3 : ℤ) • (𝟙 M) = 𝟙 M := by
  have h : (3 : ℤ) = 1 + 2 := rfl
  rw [h, add_smul, one_smul, source_two_eq_zero, add_zero]

/-- **Source scalar-two kills every native Ext class of the quotient module.**
For $R=\mathbb Z/4$, the quotient module $M=\mathbb Z/2$, $n:\mathbb N$ and
$e\in\operatorname{Ext}^{n}_R(M,M)$, the source coefficient is
$\operatorname{Ext.mk}_0(2\mathrm{id}_M);e=0$.

Source: derived here. -/
lemma source_two_ext (n : ℕ) (e : Ext M M n) :
    (Ext.mk₀ ((2 : ℤ) • (𝟙 M))).comp e (zero_add n) = 0 := by
  rw [source_two_eq_zero, Ext.mk₀_zero, Ext.zero_comp]

/-- **Source scalar-three fixes every native Ext class of the quotient module.**
For $R=\mathbb Z/4$, the quotient module $M=\mathbb Z/2$, $n:\mathbb N$ and
$e\in\operatorname{Ext}^{n}_R(M,M)$, the source coefficient is
$\operatorname{Ext.mk}_0(3\mathrm{id}_M);e=e$.

Source: derived here. -/
lemma source_three_ext (n : ℕ) (e : Ext M M n) :
    (Ext.mk₀ ((3 : ℤ) • (𝟙 M))).comp e (zero_add n) = e := by
  rw [source_three_eq_identity, Ext.mk₀_id_comp]

/-- **Source scalar-three retains the nonzero classes in every positive degree.**
For $R=\mathbb Z/4$ and $M=\mathbb Z/2$, let $hS$ be the proved self-extension
$M\xrightarrow{i}R\xrightarrow{\rho}M$, $i(1)=2$, and define
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. Then
$\operatorname{Ext.mk}_0(3\mathrm{id}_M);e_{n+1}\ne0$ for every $n:\mathbb N$.

Source: derived here. -/
lemma source_three_positive_ext_ne_zero (n : ℕ) :
    (Ext.mk₀ ((3 : ℤ) • (𝟙 M))).comp (higherExtClass n) (zero_add (n + 1)) ≠ 0 := by
  rw [source_three_ext]
  exact higherExtClass_ne_zero n

variable [HasInjectiveResolutions C]

/-- **The canonical chart computes source scalar-two on the same derived class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with the quotient action, assume
$\mathrm{HasInjectiveResolutions}\ C$ for $C=\operatorname{ModuleCat}^{0}_R$.
Let $\kappa_M^{n+1}$ be the existing canonical comparison and
$b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$, where $e_{n+1}$ is the actual positive Ext class.
Then $R^{n+1}((2\mathrm{id}_M)^*)_M(b_{n+1})=0$.

Here $R=\operatorname{ZMod}(4)$ and $M=\operatorname{ModuleCat.of}_R(\operatorname{ZMod}(2))$
has the quotient action $r\cdot m=\rho(r)m$. Let $hS$ certify
$S=(M\xrightarrow{i}\operatorname{ModuleCat.of}_R(R)\xrightarrow{\rho}M)$, $i(1)=2$. Define
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. The chart is
$\kappa_M^{n+1}(M):R^{n+1}\operatorname{Hom}_R(M,-)(M)\simeq\operatorname{Ext}^{n+1}_R(M,M)$,
and $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$.

Fix $n,r:\mathbb N$; $\rho:\operatorname{ZMod}(4)\to\operatorname{ZMod}(2)$ is reduction.

Source: derived here. -/
lemma source_two_higherDerivedClass (n : ℕ) :
    (NatTrans.rightDerived
      (preadditiveCoyoneda.map (((2 : ℤ) • (𝟙 M)).op)) (n + 1)).app M
        (higherDerivedClass n) = 0 := by
  let κ := (rightDerivedCoyonedaIsoExtFunctorObj M (n + 1)).app M
  apply (AddCommGrpCat.mono_iff_injective κ.hom).1 inferInstance
  have h := ConcreteCategory.congr_hom
    (rightDerivedCoyonedaIsoExtFunctorObj_source ((2 : ℤ) • (𝟙 M)) (n + 1) M)
    (higherDerivedClass n)
  change κ.hom _ = κ.hom 0
  rw [map_zero]
  change κ.hom _ = 0
  calc
    _ = (((extFunctor (n + 1)).map (((2 : ℤ) • (𝟙 M)).op)).app M)
        (κ.hom (higherDerivedClass n)) := h
    _ = 0 := source_two_ext (n + 1) _

/-- **The canonical chart computes source scalar-three on the same nonzero derived class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with the quotient action, assume
$\mathrm{HasInjectiveResolutions}\ C$ for $C=\operatorname{ModuleCat}^{0}_R$.
Let $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$, with the existing canonical comparison
and the class of the actual self-extension $M\to R\to M$ iterated $n+1$ times.
Then $R^{n+1}((3\mathrm{id}_M)^*)_M(b_{n+1})=b_{n+1}\ne0$.

Here $R=\operatorname{ZMod}(4)$ and $M=\operatorname{ModuleCat.of}_R(\operatorname{ZMod}(2))$
has the quotient action $r\cdot m=\rho(r)m$. Let $hS$ certify
$S=(M\xrightarrow{i}\operatorname{ModuleCat.of}_R(R)\xrightarrow{\rho}M)$, $i(1)=2$. Define
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. The chart is
$\kappa_M^{n+1}(M):R^{n+1}\operatorname{Hom}_R(M,-)(M)\simeq\operatorname{Ext}^{n+1}_R(M,M)$,
and $b_{n+1}=\kappa_M^{n+1}(M)^{-1}(e_{n+1})$.

Fix $n,r:\mathbb N$; $\rho:\operatorname{ZMod}(4)\to\operatorname{ZMod}(2)$ is reduction.

Source: derived here. -/
lemma source_three_higherDerivedClass (n : ℕ) :
    (NatTrans.rightDerived
      (preadditiveCoyoneda.map (((3 : ℤ) • (𝟙 M)).op)) (n + 1)).app M
        (higherDerivedClass n) = higherDerivedClass n := by
  let κ := (rightDerivedCoyonedaIsoExtFunctorObj M (n + 1)).app M
  apply (AddCommGrpCat.mono_iff_injective κ.hom).1 inferInstance
  have h := ConcreteCategory.congr_hom
    (rightDerivedCoyonedaIsoExtFunctorObj_source ((3 : ℤ) • (𝟙 M)) (n + 1) M)
    (higherDerivedClass n)
  calc
    _ = (((extFunctor (n + 1)).map (((3 : ℤ) • (𝟙 M)).op)).app M)
        (κ.hom (higherDerivedClass n)) := h
    _ = _ := source_three_ext (n + 1) _

end MathlibExtTest.ModFourSourceCoefficientResolution
