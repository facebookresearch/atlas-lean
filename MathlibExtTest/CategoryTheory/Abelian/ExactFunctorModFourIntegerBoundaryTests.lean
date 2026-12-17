/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorConnectingSquares
public import MathlibExt.CategoryTheory.Abelian.Ext.ExtensionClassSplittingReflection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# The original mod-four extension stays non-split over the integers

Restriction of scalars along $\mathbb Z\to\mathbb Z/4$ is exact. The original
sequence $\mathbb Z/2\to\mathbb Z/4\to\mathbb Z/2$, with injection $1\mapsto2$,
has no additive section even after restriction. Its actual mapped Ext-one
class is nonzero, annihilated by two and fixed by three. The signed connecting
square uses the original native connecting map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MathlibExtTest.ModFourAllPositiveExt

namespace MathlibExtTest.ExactFunctorModFourIntegerBoundary

/-- **The actual restriction from mod-four modules to integer modules.**
Let $R=\mathbb Z/4$ and $C=\operatorname{ModuleCat}^{0}_R$. The native functor
$F:C\to\operatorname{ModuleCat}^{0}_{\mathbb Z}$ restricts scalars along
$\mathbb Z\to R$. Its finite-limit and finite-colimit preservation are native instances.

Source: derived here. -/
abbrev integerRestriction : C ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom R)

/-- **The original quotient has no integer-linear section.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$ with the reduction action,
$M=\operatorname{ModuleCat.of}_R(M_0)$ and $P=\operatorname{ModuleCat.of}_R(R)$.
Use the actual $S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$ and
$p=\rho:R\to M_0$, and let $F$ restrict scalars to $\mathbb Z$.
There is no $r:F(M)\to F(P)$ with $r;F(p)=\mathrm{id}_{F(M)}$: every element of
$R$ killed by doubling reduces to zero, while such a section would lift one.

Source: derived here. -/
lemma integer_quotient_has_no_section :
    ¬ ∃ r : (S.map integerRestriction).X₃ ⟶ (S.map integerRestriction).X₂,
      r ≫ (S.map integerRestriction).g = 𝟙 (S.map integerRestriction).X₃ := by
  rintro ⟨r, hr⟩
  have hdouble : (r.hom (1 : M₀) : R) + r.hom (1 : M₀) = 0 := by
    rw [← r.hom.map_add, show (1 : M₀) + 1 = 0 by decide, map_zero]
  have hparity : ∀ u : R, u + u = 0 → p u = 0 := by
    decide
  have hquotient : p (r.hom (1 : M₀)) = (1 : M₀) := by
    have h := congrArg (fun f => f.hom (1 : M₀)) hr
    change p (r.hom (1 : M₀)) = (1 : M₀) at h
    exact h
  exact one_ne_zero (hquotient.symm.trans (hparity _ hdouble))

/-- **The actual mapped extension class is nonzero over the integers.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with its quotient action and
$S=(M\xrightarrow{1\mapsto2}R\xrightarrow{\rho}M)$, with the earned short exactness
$h_S$. For native restriction $F$ to $\mathbb Z$, its actual class satisfies
$F_*[S]\ne0$ in $\operatorname{Ext}^1_{\mathbb Z}(F(M),F(M))$.

Source: derived here. -/
lemma integer_extension_class_ne_zero :
    (hS.extClass.mapExactFunctor integerRestriction :
      Ext (integerRestriction.obj M) (integerRestriction.obj M) 1) ≠ 0 := by
  rw [Ext.mapExactFunctor_extClass]
  exact ShortComplex.ShortExact.extClass_ne_zero_of_no_section
    (hS.map_of_exact integerRestriction) integer_quotient_has_no_section

/-- **Two annihilates the actual integer extension class.**
Let $S=(\mathbb Z/2\xrightarrow{1\mapsto2}\mathbb Z/4\xrightarrow{\rho}\mathbb Z/2)$
with its original short exactness, and let $F$ restrict scalars to $\mathbb Z$.
The integer scalar action satisfies $2\cdot F_*[S]=0$ in the actual target Ext-one group.

Source: derived here. -/
lemma two_integer_extension_class :
    (2 : ℤ) • (hS.extClass.mapExactFunctor integerRestriction :
      Ext (integerRestriction.obj M) (integerRestriction.obj M) 1) = 0 := by
  have h := congrArg (integerRestriction.mapExtAddHom M M 1) (two_ext_eq_zero 1 hS.extClass)
  simpa only [map_zsmul, map_zero, Functor.mapExtAddHom_apply] using h

/-- **Three fixes the nonzero actual integer extension class.**
Let $S=(\mathbb Z/2\xrightarrow{1\mapsto2}\mathbb Z/4\xrightarrow{\rho}\mathbb Z/2)$
with its original short exactness, and let $F$ restrict scalars to $\mathbb Z$.
Its actual nonzero target class satisfies $3\cdot F_*[S]=F_*[S]$.

Source: derived here. -/
lemma three_integer_extension_class :
    (3 : ℤ) • (hS.extClass.mapExactFunctor integerRestriction :
      Ext (integerRestriction.obj M) (integerRestriction.obj M) 1) =
        hS.extClass.mapExactFunctor integerRestriction := by
  have h := congrArg (integerRestriction.mapExtAddHom M M 1) (three_ext_eq_self 1 hS.extClass)
  simpa only [map_zsmul, Functor.mapExtAddHom_apply] using h

/-- **The native signed connecting square holds on the original identity class.**
Let $S=(M\to\mathbb Z/4\to M)$ with $M=\mathbb Z/2$, injection $1\mapsto2$,
quotient $\rho$ and earned short exactness $h_S$. Let $F$ restrict scalars to
$\mathbb Z$. For the original $e_0=\operatorname{Ext.mk}_0(\mathrm{id}_M)$,
$F_*(\delta_S(e_0))=\delta_{F(S)}(\operatorname{Ext.mk}_0(\mathrm{id}_{F(M)}))$,
with the native degree-one minus sign preserved.

Source: derived here. -/
lemma signed_integer_boundary_of_identity :
    (Ext.δ hS 0 1 rfl (Ext.mk₀ (𝟙 M))).mapExactFunctor integerRestriction =
      Ext.δ (hS.map_of_exact integerRestriction) 0 1 rfl
        (Ext.mk₀ (𝟙 (integerRestriction.obj M))) := by
  simpa only [Ext.mapExactFunctor_mk₀, Functor.map_id] using
    Ext.mapExactFunctor_signedConnecting integerRestriction hS rfl (Ext.mk₀ (𝟙 M))

end MathlibExtTest.ExactFunctorModFourIntegerBoundary
