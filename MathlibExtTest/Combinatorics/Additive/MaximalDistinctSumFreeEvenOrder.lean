/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeEvenOrder

namespace MetaMathlibExt.maxDistinctSumFreeCount_even_order

-- With every `αᵢ = 1`, the theorem covers the groups `ℤ₂ʳ ⊕ K`.
example : ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (r : ℕ) (K : Type) [AddCommGroup K]
    [Fintype K], 1 ≤ r → Odd (Fintype.card K) →
    n₀ ≤ Fintype.card (((_ : Fin r) → ZMod (2 ^ 1)) × K) →
    (C : ℝ) ≤ (Fintype.card (((_ : Fin r) → ZMod (2 ^ 1)) × K) : ℝ) / 2 ^ r →
    (2 : ℝ) ^ ((1 / 4 - ε) * Fintype.card (((_ : Fin r) → ZMod (2 ^ 1)) × K)) ≤
      maxDistinctSumFreeCount (((_ : Fin r) → ZMod (2 ^ 1)) × K) := by
  obtain ⟨C, hC⟩ := maxDistinctSumFreeCount_even_order
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨n₀, h⟩ := hC ε hε
  exact ⟨n₀, fun r K _ _ hr hK hn hCn =>
    (h r (fun _ => 1) K hr (fun _ => le_rfl) hK hn hCn).1⟩

-- The two bounds pin the exponent: once `n` is large, `f*(G)` lies strictly between
-- `2 ^ (n / 5)` and `2 ^ (n / 3)`.
example : ∃ C n₀ : ℕ, ∀ (r : ℕ) (α : Fin r → ℕ) (K : Type) [AddCommGroup K] [Fintype K],
    1 ≤ r → (∀ i, 1 ≤ α i) → Odd (Fintype.card K) →
    n₀ ≤ Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) →
    (C : ℝ) ≤ (Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) : ℝ) / 2 ^ r →
    (2 : ℝ) ^ ((1 / 5 : ℝ) * Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K)) ≤
        maxDistinctSumFreeCount (((i : Fin r) → ZMod (2 ^ α i)) × K) ∧
      (maxDistinctSumFreeCount (((i : Fin r) → ZMod (2 ^ α i)) × K) : ℝ) ≤
        (2 : ℝ) ^ ((1 / 3 : ℝ) * Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K)) := by
  obtain ⟨C, hC⟩ := maxDistinctSumFreeCount_even_order
  obtain ⟨n₀, h⟩ := hC (1 / 20) (by norm_num)
  refine ⟨C, n₀, fun r α K _ _ hr hα hK hn hCn => ?_⟩
  obtain ⟨hlo, hhi⟩ := h r α K hr hα hK hn hCn
  constructor
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlo
    norm_num
  · refine hhi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : (0 : ℝ) ≤ Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) := Nat.cast_nonneg _
    nlinarith

end MetaMathlibExt.maxDistinctSumFreeCount_even_order
