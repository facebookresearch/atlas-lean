/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialCRTNaturality
public import MathlibExtTest.Algebra.Homology.TensorSixCoefficientExtObjectTests
public import Mathlib.Tactic.NormNum

/-!
# Positive primary Ext components of the original tensor-six source

The original nonexact functor $F(M)=(\mathbb Z/6)\otimes_{\mathbb Z}M$, followed
by the underlying-group functor, sends $\mathbb Z$ to an object canonically
isomorphic to $\mathbb Z/6$. Its existing positive Ext class splits into the
nonzero two-primary and three-primary classes with original values $3$ and
$-2=4$. The coefficient-module decomposition remains valid although $F$
destroys the original integer-six monomorphism.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.TensorSixCoefficientExtObject

namespace MathlibExtTest.TensorSixPrimaryExt

attribute [local instance] MathlibExtTest.TensorSixCoefficientExtObject.nativeHasExt

/-- **The actual coefficient Ext module.** Use the original nonexact tensor-six
functor $F$, its mapped identity-functor endomorphisms and degree-one target
$\mathbb Z/6$, without defining any map on Ext induced by $F$.

Source: derived here.
-/
abbrev M := (F.coefficientExtTargetFunctor coefficients regular 1).obj target

/-- **The original polynomial representation.** Integer polynomials in the
identity of the cyclic target act linearly on the actual coefficient Ext module.

Source: derived here.
-/
abbrev ρ : Polynomial ℤ →+* Module.End (End I)ᵐᵒᵖ M :=
  F.coefficientExtPolynomialLinearRingHom coefficients regular target 1 (End.of (𝟙 target))

/-- **The two actual constant polynomial factors.** The factors are $2$ and $3$.

Source: derived here.
-/
def p : Polynomial ℤ := Polynomial.C 2
/-- **The second actual constant factor.** Use the original constant polynomial $3$.

Source: derived here.
-/
def q : Polynomial ℤ := Polynomial.C 3

/-- **The original integer Bezout coefficients.** The coefficients $-1,1$
realize $(-1)2+1\cdot3=1$ in the integer polynomial ring.

Source: derived here.
-/
theorem bezout : Polynomial.C (-1 : ℤ) * p + Polynomial.C (1 : ℤ) * q = 1 := by
  norm_num [p, q, ← Polynomial.C_mul, ← Polynomial.C_add]

/-- **The actual constant factors are coprime.** The original Bezout identity
proves coprimality of $2$ and $3$ in $\mathbb Z[T]$.

Source: derived here.
-/
theorem coprime : IsCoprime p q := ⟨Polynomial.C (-1), Polynomial.C 1, bezout⟩

/-- **The original polynomial product is six.** The two original constant
factors multiply to $6$ in $\mathbb Z[T]$.

Source: derived here.
-/
theorem product_six : p * q = Polynomial.C (6 : ℤ) := by
  norm_num [p, q, ← Polynomial.C_mul]

/-- **A constant polynomial acts by its original integer multiple.** For every
$r\in\mathbb Z$ and actual coefficient Ext class $\xi$, $\rho(r)\xi=r\xi$.

Source: derived here.
-/
theorem constant_eval (r : ℤ) (ξ : M) : ρ (Polynomial.C r) ξ = r • ξ := by
  have hC : Polynomial.C r = (r : Polynomial ℤ) := by
    simpa using (Polynomial.C : ℤ →+* Polynomial ℤ).map_intCast r
  rw [hC, map_intCast, Module.End.intCast_def]
  rfl

/-- **The original cyclic quotient value.** The native cyclic Ext chart followed
by the quotient's actual identity lift reads a class in $\mathbb Z/6$.

Source: derived here.
-/
def residueValue : ZMod 6 ⧸ (nsmulAddMonoidHom (α := ZMod 6) 6).range →+ ZMod 6 :=
  QuotientAddGroup.lift (nsmulAddMonoidHom (α := ZMod 6) 6).range
    (AddMonoidHom.id (ZMod 6)) (by
      rintro x ⟨y, rfl⟩
      change (6 : ℕ) • y = 0
      rw [nsmul_eq_mul, show (6 : ZMod 6) = 0 from by decide, zero_mul])

/-- **The actual cyclic value from the original quotient chart.** Compose the
native cyclic Ext equivalence with the computed identity lift on its coefficient quotient.

Source: derived here.
-/
def cyclicValue : Ext.{1} target target 1 →+ ZMod 6 :=
  residueValue.comp
    (AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target).toAddMonoidHom

/-- **The cyclic reader retains the original positive class.** The existing
positive class from the original coefficient $1$ has cyclic value $1$.

Source: derived here.
-/
theorem cyclicValue_originalPositive : cyclicValue originalPositive = 1 := by
  change residueValue ((AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target)
    ((AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target).symm
      (QuotientAddGroup.mk (1 : ZMod 6)))) = 1
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- **The original inverse tensor-unitor source map on Ext.** Native
precomposition by the actual inverse of the tensor-unitor source Iso returns
classes from $\operatorname{Ext}^1(F(\mathbb Z),\mathbb Z/6)$ to the cyclic group.

Source: derived here.
-/
def sourceUndo : M →+ Ext.{1} target target 1 :=
  Ext.precomp (Ext.mk₀ sourceIso.inv) target (zero_add 1)

/-- **The actual mapped-source cyclic reader.** Compose native source
precomposition with the original cyclic quotient value.

Source: derived here.
-/
def mappedValue : M →+ ZMod 6 := cyclicValue.comp sourceUndo

/-- **The actual inverse source chart returns the original positive class.**
The original mapped positive class is undone by the native tensor-unitor inverse.

Source: derived here.
-/
theorem sourceUndo_mappedPositive : sourceUndo mappedPositive = originalPositive := by
  change (Ext.mk₀ sourceIso.inv).comp
    ((Ext.mk₀ sourceIso.hom).comp originalPositive (zero_add 1)) (zero_add 1) = _
  rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- **The actual mapped positive class has value one.** The reader uses only
native source precomposition and the original cyclic chart.

Source: derived here.
-/
theorem mappedValue_mappedPositive : mappedValue mappedPositive = 1 := by
  change cyclicValue (sourceUndo mappedPositive) = 1
  rw [sourceUndo_mappedPositive, cyclicValue_originalPositive]

/-- **Six kills the original positive cyclic class.** The native quotient chart
sends six copies of the original class to the quotient of the literal zero
coefficient in $\mathbb Z/6$.

Source: derived here.
-/
theorem originalPositive_six : (6 : ℤ) • originalPositive = 0 := by
  let e := AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target
  let π := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := ZMod 6) 6).range
  change (6 : ℤ) • e.symm (π (1 : ZMod 6)) = 0
  rw [← map_zsmul, ← map_zsmul, six_smul, map_zero, map_zero]

/-- **Six kills the actual mapped positive class.** Native additive
precomposition transports the original six-annihilation equation through the
actual tensor-unitor source chart.

Source: derived here.
-/
theorem mappedPositive_six : (6 : ℤ) • (show M from mappedPositive) = 0 := by
  let f : Ext.{1} target target 1 →+ M :=
    Ext.precomp (Ext.mk₀ sourceIso.hom) target (zero_add 1)
  change (6 : ℤ) • f originalPositive = 0
  rw [← map_zsmul, originalPositive_six, map_zero]

/-- **The original positive product-kernel element.** The actual mapped class
lies in the original kernel of the product polynomial $2\cdot3$.

Source: derived here.
-/
def positiveKernel : F.coefficientExtPolynomialKernel coefficients regular target 1
    (End.of (𝟙 target)) (p * q) :=
  ⟨mappedPositive, by
    change ρ (p * q) mappedPositive = 0
    rw [product_six, constant_eval, mappedPositive_six]⟩

/-- **The actual primary component pair.** Apply the canonical primary-kernel
equivalence to the original mapped positive class.

Source: derived here.
-/
def components := F.coefficientExtPolynomialPrimaryKernelEquiv coefficients regular
  target 1 (End.of (𝟙 target)) p q coprime positiveKernel

/-- **Both primary values are computed from the original class.** The actual
components have values $3\xi$ and $-2\xi$, corresponding to residues $3$ and $4$.

Source: derived here.
-/
theorem components_values : ((components.1 : M), (components.2 : M)) =
    ((3 : ℤ) • (show M from mappedPositive), (-2 : ℤ) • (show M from mappedPositive)) := by
  change (((LinearMap.CoprimeOperators.kernelEquiv ρ p q coprime positiveKernel).1 : M),
    ((LinearMap.CoprimeOperators.kernelEquiv ρ p q coprime positiveKernel).2 : M)) = _
  rw [LinearMap.CoprimeOperators.kernelEquiv_apply ρ p q coprime
    (Polynomial.C (-1)) (Polynomial.C 1) bezout]
  change (ρ (Polynomial.C 1) (ρ q mappedPositive),
    ρ (Polynomial.C (-1)) (ρ p mappedPositive)) = _
  simp only [p, q, constant_eval, one_smul, smul_smul]
  norm_num

/-- **The first primary component is nonzero.** Its original cyclic value is
$3\in\mathbb Z/6$, so the two-primary component does not vanish.

Source: derived here.
-/
theorem first_primary_ne_zero : components.1 ≠ 0 := by
  intro h
  have he : mappedValue ((3 : ℤ) • (show M from mappedPositive)) = 0 := by
    rw [← congrArg Prod.fst components_values, h]
    exact map_zero mappedValue
  rw [map_zsmul, mappedValue_mappedPositive] at he
  exact (by decide : (3 : ℤ) • (1 : ZMod 6) ≠ 0) he

/-- **The second primary component is nonzero.** Its original cyclic value is
$-2=4\in\mathbb Z/6$, so the three-primary component does not vanish.

Source: derived here.
-/
theorem second_primary_ne_zero : components.2 ≠ 0 := by
  intro h
  have he : mappedValue ((-2 : ℤ) • (show M from mappedPositive)) = 0 := by
    rw [← congrArg Prod.snd components_values, h]
    exact map_zero mappedValue
  rw [map_zsmul, mappedValue_mappedPositive] at he
  exact (by decide : (-2 : ℤ) • (1 : ZMod 6) ≠ 0) he

/-- **The actual two components add back to the original positive class.**
The computed values $3\xi$ and $-2\xi$ reconstruct $\xi$ in the original Ext group.

Source: derived here.
-/
theorem components_reconstruct : (components.1 : M) + (components.2 : M) =
    (show M from mappedPositive) := by
  rw [congrArg Prod.fst components_values, congrArg Prod.snd components_values,
    ← add_smul]
  norm_num

/-- **The nonexact source functor remains nonexact.** The existing integer-six
monomorphism is destroyed by $F$ even though both computed primary Ext
components are nonzero. No map on Ext induced by $F$ is used.

Source: derived here.
-/
theorem original_source_nonexact : ¬ F.PreservesMonomorphisms :=
  mapped_source_not_preservesMonomorphisms

end MathlibExtTest.TensorSixPrimaryExt
