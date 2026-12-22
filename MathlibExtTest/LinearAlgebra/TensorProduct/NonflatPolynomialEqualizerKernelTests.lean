/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Maps
import MathlibExt.LinearAlgebra.TensorProduct.NonflatPolynomialEqualizerKernel

/-!
# Reading the kernel element in the native scalar quotient

The unit tensor of `2X` maps to zero in the target equalizer. In the source it maps to
its nonzero class modulo twice the integral equalizer: division by two there would
require `X` to belong to that equalizer, contrary to its two evaluations in `ZMod 4`.
-/

open Polynomial
open scoped TensorProduct Pointwise

noncomputable section

namespace NonflatPolynomialEqualizerKernelTests

private abbrev A := Polynomial ℤ
private abbrev K := ZMod 2
private abbrev Q := ZMod 4
private abbrev eval0 : A →ₐ[ℤ] Q := aeval (0 : Q)
private abbrev eval2 : A →ₐ[ℤ] Q := aeval (2 : Q)
private abbrev E := AlgHom.equalizer eval0 eval2
private abbrev comparison := AlgHom.tensorEqualizer K K eval0 eval2

local instance : Module ℤ A := Algebra.toModule
local instance : Module ℤ K := Algebra.toModule
local instance : Module ℤ (↥E) := Algebra.toModule

private def p : E := ⟨C 2 * X, by
  change eval0 (C 2 * X) = eval2 (C 2 * X)
  simp only [map_mul, aeval_C, aeval_X]
  decide⟩

private theorem variable_missing : (X : A) ∉ E := by
  intro h
  have he : eval0 (X : A) = eval2 (X : A) := h
  rw [aeval_X, aeval_X] at he
  exact (by decide : (0 : Q) ≠ 2) he

private abbrev I : Ideal ℤ := Ideal.span {(2 : ℤ)}
private def toQuotient : K ⊗[ℤ] E ≃ₗ[ℤ] ((↥E) ⧸ (I • ⊤ : Submodule ℤ E)) :=
  (TensorProduct.congr
      (Int.quotientSpanNatEquivZMod 2).symm.toAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl ℤ (↥E))).trans (TensorProduct.quotTensorEquivQuotSMul (↥E) I)

private theorem quotient_read : toQuotient ((1 : K) ⊗ₜ[ℤ] p) = Submodule.Quotient.mk p := by
  change TensorProduct.quotTensorEquivQuotSMul (↥E) I
    ((TensorProduct.congr (Int.quotientSpanNatEquivZMod 2).symm.toAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl ℤ (↥E))) ((1 : K) ⊗ₜ[ℤ] p)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change TensorProduct.quotTensorEquivQuotSMul (↥E) I
    ((Int.quotientSpanNatEquivZMod 2).symm (1 : K) ⊗ₜ[ℤ] p) = _
  rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

/-- The source tensor survives because its integral witness is not twice an equalizer member. -/
example : (1 : K) ⊗ₜ[ℤ] p ≠ 0 := by
  intro h
  have he := congrArg toQuotient h
  rw [quotient_read, map_zero] at he
  have hp := (Submodule.Quotient.mk_eq_zero (p := (I • ⊤ : Submodule ℤ E))).mp he
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hp
  obtain ⟨q, -, hq⟩ := hp
  have hpoly := congrArg (fun u : E ↦ u.val) hq
  change (2 : ℤ) • q.val = C 2 * (X : A) at hpoly
  have hX : q.val = (X : A) := by
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro n
    have hc := congrArg (lcoeff ℤ n) hpoly
    rw [map_smul] at hc
    change 2 * q.val.coeff n = (C 2 * (X : A)).coeff n at hc
    rw [coeff_C_mul] at hc
    change q.val.coeff n = (X : A).coeff n
    omega
  exact variable_missing (hX ▸ q.property)

/-- The same native source tensor has zero image under the actual comparison. -/
example : comparison ((1 : K) ⊗ₜ[ℤ] p) = 0 := by
  apply Subtype.ext
  rw [AlgHom.coe_tensorEqualizer, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (1 : K) ⊗ₜ[ℤ] (algebraMap ℤ A 2 * X) = 0
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
    show algebraMap ℤ K 2 = 0 by decide,
    zero_mul, TensorProduct.zero_tmul]

example : ¬ Function.Injective comparison := by
  intro h
  obtain ⟨q, -, hq, hz⟩ := exists_tmul_ne_zero_tensorEqualizer_aeval_zmod_eq_zero
  exact hq (h (hz.trans (map_zero comparison).symm))

end NonflatPolynomialEqualizerKernelTests
