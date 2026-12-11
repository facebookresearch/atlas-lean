/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.LargeSumFreeSets

open MetaMathlibExt

-- `ZMod 2` is of type I(2), and its sum-free set `{1}` has density `1/2 > 4/9`; the
-- homomorphism sends `1` to the middle third `{1}` of `ZMod 2`.
example : ∃ ψ : ZMod 2 →+ ZMod 2,
    ∀ a ∈ ({1} : Set (ZMod 2)), (ψ a).val ∈ Finset.Icc (0 + 1) (2 * 0 + 1) := by
  refine exists_addMonoidHom_zmod_of_large_sumFree (k := 0) ?_ rfl ?_ ?_
  · exact ⟨Nat.prime_two, rfl, by simp, fun q hq _ _ => hq.two_le⟩
  · intro x hx y hy hxy
    simp only [Set.mem_singleton_iff] at hx hy hxy
    subst hx hy
    exact absurd hxy (by decide)
  · simp only [ZMod.card, Set.ncard_singleton]
    norm_num

-- A large sum-free set of a group of type I(p) avoids the kernel of the homomorphism.
example {G : Type*} [AddCommGroup G] [Fintype G] {p k : ℕ} (hG : IsTypeOneGroup G p)
    (hpk : p = 3 * k + 2) {A : Set G} (hA : IsSumFreeSet A)
    (hcard : ((1 : ℝ) / 3 + 1 / (3 * (p + 1))) * Fintype.card G < A.ncard) :
    ∃ ψ : G →+ ZMod p, ∀ a ∈ A, ψ a ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_zmod_of_large_sumFree hG hpk hA hcard
  refine ⟨ψ, fun a ha h0 => ?_⟩
  have := hψ a ha
  rw [h0, ZMod.val_zero, Finset.mem_Icc] at this
  omega
