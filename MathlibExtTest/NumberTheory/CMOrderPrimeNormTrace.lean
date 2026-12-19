/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CMOrderPrimeNormTrace
import Mathlib.Tactic.NormNum.Prime

#print axioms QuadraticAlgebra.cm_order_prime_norm_trace_coordinates
#print axioms QuadraticAlgebra.norm_trace_coordinates

open QuadraticAlgebra in
/-- For `a = -1`, `b = 1` (so `D = -3`) and `p = 7`, the inverse at `(t, v) = (1, -3)` is
`2 - 3ω`, of trace `1` and norm `7`, and `ℤ[2 - 3ω]` has additive index `3`. -/
example : ∃ e : {z : QuadraticAlgebra ℤ (-1) 1 // z.norm = ((7:ℕ):ℤ)} ≃
      {q : ℤ × ℤ // 4*((7:ℕ):ℤ) = q.1^2 - discr (-1) 1 * q.2^2},
    ∀ h, (e.symm ⟨(1, -3), h⟩).val = ⟨2, -3⟩ ∧ trace (⟨2, -3⟩ : QuadraticAlgebra ℤ (-1) 1) = 1 ∧
      (⟨2, -3⟩ : QuadraticAlgebra ℤ (-1) 1).norm = 7 ∧
      (Algebra.adjoin ℤ {(⟨2, -3⟩ : QuadraticAlgebra ℤ (-1) 1)}).toSubring.toAddSubgroup.index
        = 3 := by
  obtain ⟨e, he⟩ := cm_order_prime_norm_trace_coordinates (-1) 1 7 (by norm_num) (by norm_num)
    (by rw [discr_def]; norm_num)
  refine ⟨e, fun h => ?_⟩
  set z := e.symm ⟨(1, -3), h⟩ with hz
  have hez : e z = ⟨(1, -3), h⟩ := by rw [hz, Equiv.apply_symm_apply]
  obtain ⟨h1, -, h3⟩ := he z
  rw [hez] at h1 h3
  simp only [Prod.mk.injEq] at h1
  obtain ⟨ht, hi⟩ := h1
  have hzv : z.val = ⟨2, -3⟩ := by
    rw [trace_def] at ht
    apply QuadraticAlgebra.ext
    · change z.val.re = 2; rw [← hi] at ht; omega
    · exact hi.symm
  refine ⟨hzv, ?_, ?_, ?_⟩
  · rw [trace_def]; rfl
  · rw [norm_def]; norm_num
  · rw [← hzv, h3]; rfl
