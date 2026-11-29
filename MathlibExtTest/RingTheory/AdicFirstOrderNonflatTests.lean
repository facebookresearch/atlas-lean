/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.AssociatedGraded.ModuleFirstOrder
import MathlibExt.RingTheory.Ideal.AssociatedGraded.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Int
meta import Mathlib.Tactic.NormNum

/-!
# First-order multiplication for a nonflat integral module

For `I = (2)` in `ℤ` and `M = ℤ/2ℤ`, the ideal annihilates `M`, so the class
`[1]` in `M/IM` is nonzero. The cotangent class of `2` in `I/I²` is also nonzero.
Their tensor over `ℤ/I` is nonzero, detected by a linear functional and the
native tensor unitor, while first-order multiplication sends it to `[2 • 1] = 0`.

The quotient scalar action and the inferred graded coefficient algebra are
used on represented elements. The kernel witness refutes injectivity of
first-order multiplication and, through its flat-module equivalence, refutes
flatness of this module over `ℤ`.
-/

open scoped Pointwise TensorProduct

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.AdicFirstOrderNonflat

private abbrev I : Ideal ℤ := Ideal.span {(2 : ℤ)}
private abbrev M := ZMod 2
private abbrev IM : Submodule ℤ M := I • ⊤
private abbrev Q := M ⧸ IM
private abbrev S := ℤ ⧸ I

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance : I.IsMaximal := by
  exact Int.ideal_span_isMaximal_of_prime 2

private instance : Field S := Ideal.Quotient.field I

private instance : Module S Q :=
  (Module.isTorsionBySet_quotient_ideal_smul M I).module

private lemma two_smul_zero (m : M) : (2 : ℤ) • m = 0 := by
  exact (Int.cast_smul_eq_zsmul (ZMod 2) (2 : ℤ) m).symm.trans
    (by
       rw [smul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by norm_num, zero_mul])

private lemma IM_eq_bot : IM = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.smul_le.mpr
  intro r hr m _
  rw [Submodule.mem_bot]
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [mul_smul, two_smul_zero]

private def qOne : Q := Submodule.Quotient.mk (1 : M)

private lemma qOne_ne_zero : qOne ≠ 0 := by
  intro h
  have hm : (1 : M) ∈ IM := (Submodule.Quotient.mk_eq_zero IM).mp h
  rw [IM_eq_bot, Submodule.mem_bot] at hm
  exact one_ne_zero hm

private def iTwo : I := ⟨2, Ideal.subset_span (by simp)⟩
private def cTwo : I.Cotangent := I.toCotangent iTwo

private lemma cTwo_ne_zero : cTwo ≠ 0 := by
  intro h
  have hm : (2 : ℤ) ∈ I ^ 2 := (I.toCotangent_eq_zero iTwo).mp h
  have hd : (2 : ℤ) ^ 2 ∣ (2 : ℤ) := by
    simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hm
  norm_num at hd

private def witness : Q ⊗[S] I.Cotangent := qOne ⊗ₜ[S] cTwo

private lemma witness_ne_zero : witness ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one S qOne_ne_zero
  let detector : Q ⊗[S] I.Cotangent →ₗ[S] I.Cotangent :=
    (TensorProduct.lid S I.Cotangent).toLinearMap.comp
      (TensorProduct.map f (LinearMap.id : I.Cotangent →ₗ[S] I.Cotangent))
  have hd : detector witness = cTwo := by
    simp only [detector, witness, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, hf]
    simpa only [one_smul] using!
      (TensorProduct.lid_tmul (R := S) (M := I.Cotangent) cTwo (1 : S))
  intro h
  have hz := congrArg detector h
  rw [hd, map_zero] at hz
  exact cTwo_ne_zero hz

private lemma witness_maps_zero : I.firstOrderMul M witness = 0 := by
  change I.firstOrderMul M
    (Submodule.Quotient.mk (1 : M) ⊗ₜ[S] I.toCotangent iTwo) = 0
  rw [Ideal.firstOrderMul_mk_tmul_toCotangent]
  have hx : (⟨(iTwo : ℤ) • (1 : M),
      Submodule.smul_mem_smul iTwo.property Submodule.mem_top⟩ : IM) = 0 := by
    apply Subtype.ext
    exact two_smul_zero (1 : M)
  rw [hx]
  rfl

example : (1 : M) ≠ 0 ∧ qOne ≠ 0 ∧ cTwo ≠ 0 :=
  ⟨one_ne_zero, qOne_ne_zero, cTwo_ne_zero⟩

example (r : ℤ) :
    (Ideal.Quotient.mk I r) • qOne = (Submodule.Quotient.mk (r • (1 : M)) : Q) := by
  change (Ideal.Quotient.mk I r) • (Submodule.Quotient.mk (1 : M) : Q) = _
  rw [Module.Quotient.mk_smul_mk]

example : (Ideal.Quotient.mk I 1) • qOne = qOne := by
  change (1 : S) • qOne = qOne
  exact one_smul S qOne

example : (Ideal.Quotient.mk I 2) • qOne = 0 := by
  change (Ideal.Quotient.mk I 2) • (Submodule.Quotient.mk (1 : M) : Q) = 0
  rw [Module.Quotient.mk_smul_mk, two_smul_zero]
  rfl

example : qOne ⊗ₜ[S] cTwo ≠ 0 := witness_ne_zero

example : I.firstOrderMul M (qOne ⊗ₜ[S] cTwo) = 0 := witness_maps_zero

example : ¬ Function.Injective (I.firstOrderMul M) := by
  intro h
  have hw : witness = 0 :=
    h (witness_maps_zero.trans (map_zero (I.firstOrderMul M)).symm)
  exact witness_ne_zero hw

example : ¬ Module.Flat ℤ M := by
  intro h
  let : Module.Flat ℤ M := h
  have hinj : Function.Injective (I.firstOrderMul M) :=
    (Ideal.firstOrderMul_bijective_of_flat I M).1
  have hw : witness = 0 :=
    hinj (witness_maps_zero.trans (map_zero (I.firstOrderMul M)).symm)
  exact witness_ne_zero hw

example (r : ℤ) :
    (inferInstance : DirectSum.GAlgebra S I.adicGradedPiece).toFun
        (Ideal.Quotient.mk I r) =
      I.adicSymbol 0 ⟨r, by simp⟩ :=
  Ideal.associatedGradedGAlgebra_toFun_mk I r

example :
    (inferInstance : DirectSum.GAlgebra S I.adicGradedPiece).toFun (1 : S) ≠ 0 := by
  intro h
  have he :
      (inferInstance : DirectSum.GAlgebra S I.adicGradedPiece).toFun (1 : S) =
        I.associatedGradedDegreeZeroEquiv (1 : S) := by
    rw [show (1 : S) = Ideal.Quotient.mk I 1 from rfl,
      Ideal.associatedGradedGAlgebra_toFun_mk,
      Ideal.associatedGradedDegreeZeroEquiv_mk]
  have hzero : I.associatedGradedDegreeZeroEquiv (1 : S) =
      I.associatedGradedDegreeZeroEquiv (0 : S) := by
    rw [← he, h, map_zero]
  exact one_ne_zero (I.associatedGradedDegreeZeroEquiv.injective hzero)

end MathlibExtTest.AdicFirstOrderNonflat
