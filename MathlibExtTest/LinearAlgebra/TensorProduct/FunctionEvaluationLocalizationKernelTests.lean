/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationLocalizationKernel
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero tensor with zero localization evaluations

In `R = ∏ n, ℤ/(2^(n+1))`, the element supported at coordinate `n` with value `1`
is killed by `2^(n+1)`, but not by `2^n`. The function taking `n` to this element
therefore has no uniform annihilator in the powers of `2`. Its numerator tensor is
nonzero even though it evaluates to zero in the same localization of `R` at each point.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationLocalizationKernelTest

private abbrev modulus (n : ℕ) := 2 ^ (n + 1)
private abbrev R := (n : ℕ) → ZMod (modulus n)
private def two : R := fun _ ↦ 2
private abbrev D := Submonoid.powers two
private def A := Localization D

local instance : CommRing A := inferInstanceAs (CommRing (Localization D))
local instance : Algebra R A := inferInstanceAs (Algebra R (Localization D))
local instance : IsLocalization D A := inferInstanceAs (IsLocalization D (Localization D))

private def spike (n : ℕ) : R := Pi.single n 1

private theorem power_at_next_modulus (n : ℕ) : (two ^ n) n ≠ 0 := by
  change (2 : ZMod (modulus n)) ^ n ≠ 0
  intro h
  have hc : (((2 : ℤ) ^ n : ℤ) : ZMod (modulus n)) = 0 := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hd' : (2 : ℤ) ^ (n + 1) ∣ 2 ^ n := by
    simpa only [modulus, Nat.cast_pow, Nat.cast_ofNat] using hd
  have hnonunit : ¬ IsUnit (2 : ℤ) := by simp [Int.isUnit_iff_abs_eq]
  exact Nat.not_succ_le_self n ((pow_dvd_pow_iff (by decide : (2 : ℤ) ≠ 0) hnonunit).mp hd')

private theorem kills_spike (n : ℕ) : two ^ (n + 1) * spike n = 0 := by
  funext m
  change (2 : ZMod (modulus m)) ^ (n + 1) * (spike n m) = 0
  by_cases h : m = n
  · subst m
    rw [spike, Pi.single_eq_same, mul_one]
    simpa only [modulus, Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (modulus n)
  · rw [spike, Pi.single_eq_of_ne h, mul_zero]

example : (0 : R) ∉ D := by
  rintro ⟨n, hn⟩
  exact power_at_next_modulus n (congrFun hn n)

example : two ≠ 0 ∧ ∃ r : R, r ≠ 0 ∧ two * r = 0 := by
  refine ⟨?_, spike 0, ?_, ?_⟩
  · intro h
    have h1 : two 1 = 0 := congrFun h 1
    exact power_at_next_modulus 1 (by simpa only [pow_one] using h1)
  · intro h
    have h0 : spike 0 0 = 0 := congrFun h 0
    rw [spike, Pi.single_eq_same] at h0
    apply power_at_next_modulus 0
    change (1 : ZMod (modulus 0)) = 0
    exact h0
  · have h := kills_spike 0
    change two ^ (1 : ℕ) * spike 0 = 0 at h
    simpa only [pow_one] using h

private abbrev S : Subalgebra R (ℕ → R) := ⊤

private def numerator : S := ⟨spike, trivial⟩

private def tensor : S ⊗[R] A := numerator ⊗ₜ[R] IsLocalization.mk' A 1 (1 : D)

private theorem tensor_mem_kernel : tensor ∈ RingHom.ker (S.tensorEvalPi A) := by
  rw [tensor, S.tmul_mk'_one_mem_ker_tensorEvalPi_iff D]
  intro n
  exact ⟨⟨two ^ (n + 1), ⟨n + 1, rfl⟩⟩, kills_spike n⟩

private theorem tensor_ne_zero : tensor ≠ 0 := by
  rw [tensor, ne_eq, S.tmul_mk'_one_eq_zero_iff D]
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := c.property
  have h := congrArg (fun f : S ↦ f.val k k) hc
  change (c : R) k * spike k k = 0 at h
  rw [← hk, spike, Pi.single_eq_same, mul_one] at h
  exact power_at_next_modulus k h

-- Both tensors have the same value at every point, but are not equal.
example : ¬ Function.Injective (S.tensorEvalPi A) := by
  intro hinj
  have hz : S.tensorEvalPi A tensor = 0 := RingHom.mem_ker.mp tensor_mem_kernel
  exact tensor_ne_zero (hinj (hz.trans (map_zero _).symm))

end FunctionEvaluationLocalizationKernelTest
