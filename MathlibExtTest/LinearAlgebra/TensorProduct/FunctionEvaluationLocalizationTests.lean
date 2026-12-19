/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationLocalization
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Int.Order.Units

/-!
# Tests for tensor evaluation in the integers with 2 inverted

A common denominator gives a nonconstant function in the tensor range. The function
`n ↦ 1 / 2^n` does not have a common denominator, even with all scalar functions available.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationLocalizationTest

private abbrev D := Submonoid.powers (2 : ℤ)
private def A := Localization D

local instance : CommRing A := inferInstanceAs (CommRing (Localization D))
local instance : Algebra ℤ A := inferInstanceAs (Algebra ℤ (Localization D))
local instance : IsLocalization D A := inferInstanceAs (IsLocalization D (Localization D))
private abbrev S : Subalgebra ℤ (ℕ → ℤ) := ⊤

local instance (priority := 2000) : Module ℤ A := Algebra.toModule
local instance (priority := 2000) : Module ℤ S := Algebra.toModule

private def denominator (n : ℕ) : D := ⟨2 ^ n, ⟨n, rfl⟩⟩

private theorem zero_notMem : (0 : ℤ) ∉ D := by
  rintro ⟨n, hn⟩
  exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hn

private theorem algebraMap_injective : Function.Injective (algebraMap ℤ A) :=
  IsLocalization.injective A (le_nonZeroDivisors_of_noZeroDivisors zero_notMem)

private def numerator : S := ⟨fun n ↦ if n = 0 then 1 else 3, trivial⟩

private def values (n : ℕ) : A := IsLocalization.mk' A (numerator.val n) (denominator 1)

private def tensor : S ⊗[ℤ] A := numerator ⊗ₜ[ℤ] IsLocalization.mk' A 1 (denominator 1)

private theorem eval_tensor (n : ℕ) : S.tensorEvalPi A tensor n = values n :=
  S.tensorEvalPi_tmul_mk'_one D numerator (denominator 1) n

example : values ∈ (S.tensorEvalPi A).range :=
  (S.mem_tensorEvalPi_range_iff_exists_denominator D values).mpr
    ⟨numerator, denominator 1, fun _ ↦ rfl⟩

example : S.tensorEvalPi A tensor 0 = IsLocalization.mk' A 1 (denominator 1) ∧
    S.tensorEvalPi A tensor 7 = IsLocalization.mk' A 3 (denominator 1) :=
  ⟨eval_tensor 0, eval_tensor 7⟩

example : S.tensorEvalPi A tensor 0 ≠ S.tensorEvalPi A tensor 7 := by
  rw [eval_tensor, eval_tensor]
  intro eq
  have h := algebraMap_injective (IsLocalization.mk'_eq_iff_eq'.mp eq)
  exact (by decide : (1 : ℤ) * 2 ^ (1 : ℕ) ≠ 3 * 2 ^ (1 : ℕ)) h

example (z : S ⊗[ℤ] A) (h : S.tensorEvalPi A z = values) : z = tensor :=
  S.tensorEvalPi_injective_of_isLocalization D zero_notMem (h.trans (funext eval_tensor).symm)

private def unbounded (n : ℕ) : A := IsLocalization.mk' A 1 (denominator n)

-- A denominator `2^k` cannot express the value `1 / 2^(k+1)` with an integer numerator.
example : unbounded ∉ (S.tensorEvalPi A).range := by
  intro h
  obtain ⟨s, d, hd⟩ := (S.mem_tensorEvalPi_range_iff_exists_denominator D unbounded).mp h
  obtain ⟨k, hk⟩ := d.property
  have hcross := algebraMap_injective (IsLocalization.mk'_eq_iff_eq'.mp (hd (k + 1)))
  have hdiv : (2 : ℤ) ^ (k + 1) ∣ 2 ^ k := by
    refine ⟨s.val (k + 1), ?_⟩
    change (2 : ℤ) ^ k = (d : ℤ) at hk
    rw [hk]
    exact (one_mul (d : ℤ)).symm.trans (hcross.trans (mul_comm _ _))
  have hnonunit : ¬ IsUnit (2 : ℤ) := by simp [Int.isUnit_iff_abs_eq]
  exact Nat.not_succ_le_self k ((pow_dvd_pow_iff (by decide : (2 : ℤ) ≠ 0) hnonunit).mp hdiv)

end FunctionEvaluationLocalizationTest
