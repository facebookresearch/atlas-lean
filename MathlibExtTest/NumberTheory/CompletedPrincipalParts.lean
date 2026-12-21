/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletedPrincipalParts

#print axioms MathlibExt.NumberTheory.completed_principal_parts

open IsDedekindDomain HeightOneSpectrum in
-- The fraction `1/6` has a nonzero local class exactly at the primes `2` and `3`.
example : ∃ e : ℚ ⧸ (algebraMap ℤ ℚ).toAddMonoidHom.range ≃+
      (Π₀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ ⧸ (v.adicCompletionIntegers ℚ).toAddSubgroup),
    ∀ v : HeightOneSpectrum ℤ, e (QuotientAddGroup.mk' _ (1 / 6 : ℚ)) v = 0 ↔
      (2 : ℤ) ∉ v.asIdeal ∧ (3 : ℤ) ∉ v.asIdeal := by
  obtain ⟨e, he⟩ := MathlibExt.NumberTheory.completed_principal_parts ℤ ℚ
  refine ⟨e, fun v ↦ ?_⟩
  rw [he, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change _ ∈ v.adicCompletionIntegers ℚ ↔ _
  have h6 : (((1 / 6 : ℚ).den : ℕ) : ℤ) = 2 * 3 := by norm_num
  refine ((mem_adicCompletionIntegers ℤ ℚ v).trans
    (by exact iff_of_eq (congrArg (· ≤ 1) (valuedAdicCompletion_eq_valuation' v _)))).trans ?_
  rw [Rat.valuation_le_one_iff_den, Algebra.algebraMap_self, RingHom.id_apply, h6,
    v.isPrime.mul_mem_iff_mem_or_mem, not_or]
