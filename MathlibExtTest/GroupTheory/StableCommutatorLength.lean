/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.StableCommutatorLength
import Mathlib.GroupTheory.Perm.Fin

/-! # Tests for commutator length and stable commutator length -/

namespace MathlibExtTest.GroupTheory.StableCommutatorLength

open MathlibExt.GroupTheory.StableCommutatorLength Filter Topology
open scoped ENNReal commutatorElement

/-- The stable commutator length of the identity is `0`, read off from the limit. -/
private theorem stableCommutatorLength_one (G : Type*) [Group G] : stableCommutatorLength (1 : G) = 0 := by
  refine tendsto_nhds_unique (tendsto_commutatorLength_pow_div (Subgroup.one_mem _)) ?_
  simp

/-- In `S₃` the `3`-cycle is the commutator of two transpositions. -/
private theorem finRotate_three_eq :
    (finRotate 3 : Equiv.Perm (Fin 3)) = ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 2⁆ := by
  decide

private theorem finRotate_three_mem : (finRotate 3 : Equiv.Perm (Fin 3)) ∈ commutator (Equiv.Perm (Fin 3)) := by
  rw [finRotate_three_eq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

-- The `3`-cycle is a single commutator but not the identity, so its commutator length is `1`.
example : commutatorLength (finRotate 3 : Equiv.Perm (Fin 3)) = 1 := by
  have h := isLeast_commutatorLength finRotate_three_mem
  have hle : (commutatorLength (finRotate 3 : Equiv.Perm (Fin 3))).toNat ≤ 1 :=
    h.2 ⟨fun _ ↦ Equiv.swap 0 1, fun _ ↦ Equiv.swap 0 2, by simp [finRotate_three_eq]⟩
  have hne : (commutatorLength (finRotate 3 : Equiv.Perm (Fin 3))).toNat ≠ 0 := by
    intro h0
    have h1 := h.1
    rw [h0] at h1
    obtain ⟨a, b, hab⟩ := h1
    simp only [List.ofFn_zero, List.prod_nil] at hab
    exact absurd hab (by decide)
  have htop := (commutatorLength_eq_top_iff _).not.mpr (not_not.mpr finRotate_three_mem)
  rw [← ENat.natCast_toNat htop]
  exact_mod_cast le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)

-- Since `(finRotate 3) ^ 3 = 1`, its stable commutator length is `0`.
example : stableCommutatorLength (finRotate 3 : Equiv.Perm (Fin 3)) = 0 := by
  have h3 : (finRotate 3 : Equiv.Perm (Fin 3)) ^ 3 = 1 := by decide
  rw [stableCommutatorLength_eq_div (by norm_num : 0 < 3) (by rw [h3]; exact Subgroup.one_mem _),
    h3, stableCommutatorLength_one, ENNReal.zero_div]

-- The square of a transposition is the identity, so the stable commutator length of the
-- transposition is that of the identity divided by `2`.
example : stableCommutatorLength (Equiv.swap (0 : Fin 3) 1) = 0 := by
  have h2 : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by rw [pow_two, Equiv.swap_mul_self]
  rw [stableCommutatorLength_eq_div (by norm_num : 0 < 2) (by rw [h2]; exact Subgroup.one_mem _),
    h2, stableCommutatorLength_one, ENNReal.zero_div]

-- In an abelian group the derived subgroup is trivial, so a nonidentity element has infinite
-- commutator length, and an element of infinite order has infinite stable commutator length.
example : commutatorLength (Multiplicative.ofAdd (1 : ℤ)) = ⊤ ∧
    stableCommutatorLength (Multiplicative.ofAdd (1 : ℤ)) = ⊤ := by
  have hbot : commutator (Multiplicative ℤ) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_top_left_eq_bot_iff_le_center,
      Subgroup.center_eq_top]
  refine ⟨(commutatorLength_eq_top_iff _).mpr ?_, stableCommutatorLength_eq_top fun m hm ↦ ?_⟩
  · rw [hbot, Subgroup.mem_bot]
    decide
  · rw [hbot, Subgroup.mem_bot, ← ofAdd_nsmul]
    simp only [nsmul_eq_mul, mul_one, ofAdd_eq_one]
    exact_mod_cast hm.ne'

end MathlibExtTest.GroupTheory.StableCommutatorLength
