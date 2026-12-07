/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.QuotSMulTopComplex
import Mathlib.Algebra.Ring.ULift
meta import Mathlib.Tactic.NormNum

/-!
# Integer differentials after quotient reduction

The integral differential ×2 is reduced by the new module functor and Mathlib's
mapHomologicalComplex. Modulo 3 the class of 1 maps to the nonzero class of 2; modulo 2
that same integral differential becomes zero. The original chain entry points retain
these values, and the native mapping also applies to a cochain complex indexed by ℤ.
A lifted coefficient ring with a small module checks independent universe inference.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory
open scoped Pointwise

namespace MathlibExtTest.QuotSMulTopComplex

private abbrev V : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private def multiplyTwo : V ⟶ V :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private abbrev K : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) (fun n => if n = 0 then multiplyTwo else 0) (by
    intro n
    simp)

private abbrev K3 :=
  ((QuotSMulTop.moduleFunctor (3 : ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private abbrev K2 :=
  ((QuotSMulTop.moduleFunctor (2 : ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K

private abbrev T3 := QuotSMulTop (3 : ℤ) ℤ
private abbrev T2 := QuotSMulTop (2 : ℤ) ℤ

private lemma two_mod3_ne_zero : (Submodule.Quotient.mk (2 : ℤ) : T3) ≠ 0 := by
  intro h
  have hm : (2 : ℤ) ∈ (3 : ℤ) • (⊤ : Submodule ℤ ℤ) :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨z, _, hz⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists (2 : ℤ) (3 : ℤ) (⊤ : Submodule ℤ ℤ)).mp hm
  have hz' : (3 : ℤ) * z = 2 := by simpa only [smul_eq_mul] using hz
  have hd : (3 : ℤ) ∣ 2 := ⟨z, hz'.symm⟩
  exact (by decide : ¬ (3 : ℤ) ∣ 2) hd

private lemma two_mod2_zero : (Submodule.Quotient.mk (2 : ℤ) : T2) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa only [smul_eq_mul, mul_one] using
    (Submodule.smul_mem_pointwise_smul (1 : ℤ) (2 : ℤ) (⊤ : Submodule ℤ ℤ)
      Submodule.mem_top)

private lemma K_d_one_zero : K.d 1 0 = multiplyTwo := by
  change ChainComplex.of.d (fun _ : ℕ => V)
    (fun n => if n = 0 then multiplyTwo else 0) (0 + 1) 0 = multiplyTwo
  rw [ChainComplex.of_d]
  rfl

private lemma mod3_value :
    K3.d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T3) =
      (Submodule.Quotient.mk (2 : ℤ) : T3) := by
  change QuotSMulTop.mapLinear (3 : ℤ) (K.d 1 0).hom
    (Submodule.Quotient.mk (1 : ℤ)) = _
  rw [K_d_one_zero]
  rfl

private lemma mod2_value :
    K2.d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T2) =
      (Submodule.Quotient.mk (2 : ℤ) : T2) := by
  change QuotSMulTop.mapLinear (2 : ℤ) (K.d 1 0).hom
    (Submodule.Quotient.mk (1 : ℤ)) = _
  rw [K_d_one_zero]
  rfl

example : K.d 1 0 (1 : ℤ) = (2 : ℤ) := by
  rw [K_d_one_zero]
  rfl

example : K3.d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T3) =
    (Submodule.Quotient.mk (2 : ℤ) : T3) := mod3_value

example : K3.d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T3) ≠ 0 := by
  rw [mod3_value]
  exact two_mod3_ne_zero

example : K2.d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T2) = 0 :=
  mod2_value.trans two_mod2_zero

example : (K.quotSMulTop (3 : ℤ)).d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T3) ≠ 0 := by
  have h := mod3_value
  change ((K.quotSMulTop (3 : ℤ)).d 1 0) (Submodule.Quotient.mk (1 : ℤ)) =
    (Submodule.Quotient.mk (2 : ℤ) : T3) at h
  intro hz
  exact two_mod3_ne_zero (h.symm.trans hz)

example : (K.quotSMulTop (2 : ℤ)).d 1 0 (Submodule.Quotient.mk (1 : ℤ) : T2) = 0 :=
  mod2_value.trans two_mod2_zero

private abbrev C : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => V) (fun i => if i = 0 then multiplyTwo else 0) (by
    intro i
    by_cases h : i = 0
    · subst i
      simp
    · simp [h])

private abbrev C3 :=
  ((QuotSMulTop.moduleFunctor (3 : ℤ)).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

private lemma C_d_zero_one : C.d 0 1 = multiplyTwo := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then multiplyTwo else 0) 0 (0 + 1) = multiplyTwo
  rw [CochainComplex.of_d]
  rfl

example : C3.d 0 1 (Submodule.Quotient.mk (1 : ℤ) : T3) =
    (Submodule.Quotient.mk (2 : ℤ) : T3) := by
  change QuotSMulTop.mapLinear (3 : ℤ) (C.d 0 1).hom
    (Submodule.Quotient.mk (1 : ℤ)) = _
  rw [C_d_zero_one]
  rfl

private abbrev BigR := ULift.{1} ℤ
private instance : Module BigR ℤ :=
  Module.compHom ℤ (ULift.ringEquiv : BigR ≃+* ℤ).toRingHom

example : ModuleCat.{0} (BigR ⧸ Ideal.span {ULift.up (3 : ℤ)}) :=
  (QuotSMulTop.moduleFunctor.{1, 0} (ULift.up (3 : ℤ))).obj (ModuleCat.of BigR ℤ)

end MathlibExtTest.QuotSMulTopComplex
