/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DegreeOneYonedaPowers
public import MathlibExt.CategoryTheory.Abelian.Ext.ScalarObstructionExtensionClass
public import MathlibExtTest.Algebra.Homology.ZModFourPeriodicExtTests
meta import Lean.Elab.Tactic.Omega

/-!
**The original projective-middle self-extension over the integers modulo four.**

Let $R=\mathbb Z/4$ and $k=\mathbb Z/2$ with the original reduction action.
The original maps $i:k\to R$, $i(1)=2$, and $\pi:R\to k$ form a short
exact sequence $0\to k\to R\to k\to0$. Its middle object is native
projective. Multiplication by two annihilates every original $R$-linear map
$R\to k$, so $i$ has no retraction and the actual native extension class is nonzero.

The source connecting products therefore have nonzero iterates in every
positive degree. No Ext class, comparison isomorphism or nonsplitting outcome
is supplied as an input. The maps and quotient exactness come from the
existing original periodic model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra

/-- **The original quotient followed by the original injection is multiplication by two.**

For the native maps $R\xrightarrow{\pi}k\xrightarrow{i}R$, the
composite sends each original residue $r$ to $2r$.

Source: derived here.
-/
theorem quotient_injection : quotient ≫ injection = double := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change injection (quotient r) = double r
  exact (show ∀ r : R, injection (quotient r) = double r from by decide) r

/-- **The original injection followed by reduction is zero.**

For $k\xrightarrow{i}R\xrightarrow{\pi}k$, both original residues
are sent to zero, since $i(1)=2$ and reduction kills two.

Source: derived here.
-/
theorem injection_quotient : injection ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change quotient (injection x) = 0
  exact (show ∀ x : k, quotient (injection x) = 0 from by decide) x

/-- **The original residue self-extension as a native short complex.**

Use the original $i:k\to R$ and reduction $\pi:R\to k$, with the
actual zero composite $\pi\circ i=0$.

Source: derived here.
-/
def residueSelfExtension : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk injection quotient injection_quotient

/-- **The original periodic quotient exactness earns self-extension exactness.**

Every $r\in R$ killed by reduction has an original multiplication-by-two
primitive. The factorization $2=i\circ\pi$ turns it into a primitive
for the original injection $i:k\to R$.

Source: derived here.
-/
theorem residueSelfExtension_exact : residueSelfExtension.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 quotient_exact x hx
  refine ⟨quotient y, ?_⟩
  change injection (quotient y) = x
  have hfactor : injection (quotient y) = double y := by
    simpa only [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom quotient_injection y
  exact hfactor.trans hy

/-- **The original maps give an actual short exact self-extension.**

The original injection is monic, reduction is epic, and their native
short complex is exact, giving $0\to k\to R\to k\to0$.

Source: derived here.
-/
theorem residueSelfExtension_shortExact : residueSelfExtension.ShortExact where
  exact := residueSelfExtension_exact
  mono_f := injection_mono
  epi_g := quotient_epi

/-- **The original injection admits no coefficient-linear retraction.**

Every $R$-linear map $f:R\to k$ kills two. A retraction of $i$ would
instead send $i(1)=2$ to the nonzero original residue unit.

Source: derived here.
-/
theorem injection_no_retraction (f : regular ⟶ residue) : injection ≫ f ≠ 𝟙 residue := by
  intro h
  have hvalue : f (2 : R) = (1 : k) := by
    simpa only [CategoryTheory.comp_apply, injection_one, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom h (1 : k)
  have hzero : f (2 : R) = 0 := by
    simpa only [CategoryTheory.comp_apply, double_apply, mul_one, ModuleCat.zero_apply] using
      ConcreteCategory.congr_hom (double_comp_hom f) (1 : R)
  exact one_ne_zero (hvalue.symm.trans hzero)

/-- **The original native self-extension class.**

Let $\sigma\in\operatorname{Ext}^1_R(k,k)$ be the native extension class
of the constructed original short exact sequence $0\to k\to R\to k\to0$.

Source: derived here.
-/
abbrev selfClass : Ext.{0} residue residue 1 := residueSelfExtension_shortExact.extClass

/-- **Native source exactness proves the original extension class is nonzero.**

If $\sigma=0$, the native long-exact source sequence lifts the original
identity class through $i$, giving an $R$-linear retraction of $i$. Its
actual value on the original residue unit contradicts the two-annihilation law.

Source: derived here.
-/
theorem selfClass_ne_zero : selfClass ≠ 0 := by
  apply Ext.extClass_ne_zero_of_scalar_obstruction residueSelfExtension_shortExact
    (1 : k) (1 : R) (2 : R) one_ne_zero
  · simpa only [smul_eq_mul, mul_one] using injection_one
  · exact show ∀ x : k, (2 : R) • x = 0 from by decide

/-- **The original self-extension has its canonical graded Yoneda powers.**

For $n\in\mathbb N$, let $\sigma^n\in\operatorname{Ext}^n_R(k,k)$
be the iterated native product of the actual self-extension class, including
the original identity class at degree zero.

Source: derived here.
-/
abbrev selfPower (n : ℕ) : Ext.{0} residue residue n := Ext.degreeOneYonedaPower selfClass n

/-- **Every original positive self-extension power is nonzero.**

The actual middle module $R$ is native projective, so the positive source
connecting map is injective. Starting with the earned nonzero class $\sigma$
gives $\sigma^{n+1}\ne0$ for every $n\ge0$.

Source: derived here.
-/
theorem selfPower_positive_ne_zero (n : ℕ) : selfPower (n + 1) ≠ 0 := by
  haveI : Projective regular := inferInstance
  intro h
  exact selfClass_ne_zero ((Ext.degreeOneYonedaPower_selfExtension_eq_zero_iff
    injection quotient injection_quotient residueSelfExtension_shortExact n).1 h)

/-- **The actual original self-extension powers retain Yoneda multiplication.**

For all $p,q\in\mathbb N$, $\sigma^p\circledast\sigma^q=\sigma^{p+q}$
in the original Ext groups of the residue module.

Source: derived here.
-/
theorem selfPower_comp (p q : ℕ) : (selfPower p).comp (selfPower q) rfl = selfPower (p + q) :=
  Ext.degreeOneYonedaPower_comp selfClass p q

end MathlibExtTest.ZModFourPositiveYoneda
