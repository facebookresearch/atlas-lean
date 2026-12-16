/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259

/-!
# Tests for product-free subsets of alternating groups

The even permutations of `Fin (n + 3)` sending `0` to `1` form a nonempty product-free subset of
`Aₙ₊₃`; the theorem bounds its density by `1 / 10` for large `n`. As a corollary, every subset of
`Aₙ` of density more than a fixed `ε > 0` contains `x`, `y` and `x * y` once `n` is large.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259

open MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259Wanted

/-- The even permutations of `Fin (n + 3)` sending `0` to `1`. -/
def zeroToOne (n : ℕ) : Set (alternatingGroup (Fin (n + 3))) :=
  {σ | (σ : Equiv.Perm (Fin (n + 3))) 0 = 1}

/-- `zeroToOne n` is product-free: if `σ 0 = 1` and `τ 0 = 1`, then `(σ * τ) 0 = σ 1 ≠ 1`. -/
theorem zeroToOne_isProductFree (n : ℕ) : (zeroToOne n).IsProductFree := by
  intro σ hσ τ hτ h
  change (σ : Equiv.Perm (Fin (n + 3))) 0 = 1 at hσ
  change (τ : Equiv.Perm (Fin (n + 3))) 0 = 1 at hτ
  change ((σ : Equiv.Perm (Fin (n + 3))) * τ) 0 = 1 at h
  rw [Equiv.Perm.mul_apply, hτ] at h
  exact absurd ((σ : Equiv.Perm (Fin (n + 3))).injective (h.trans hσ.symm)) (by simp)

/-- `zeroToOne n` is nonempty: it contains the `3`-cycle `swap 0 1 * swap 1 2`. -/
theorem zeroToOne_nonempty (n : ℕ) : (zeroToOne n).Nonempty := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by simp
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by
    rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_two]; omega
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by
    rw [Ne, Fin.ext_iff, Fin.val_one, Fin.val_two]; omega
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    simp
  · change Equiv.swap (0 : Fin (n + 3)) 1 (Equiv.swap 1 2 0) = 1
    rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]

/-- For large `n`, the nonempty product-free set `zeroToOne n` has at most a tenth of the elements
of `Aₙ₊₃`. -/
theorem ncard_zeroToOne_le : ∃ N : ℕ, ∀ n, N ≤ n →
    ((zeroToOne n).ncard : ℝ) ≤ 1 / 10 * Nat.card (alternatingGroup (Fin (n + 3))) := by
  obtain ⟨N, hN⟩ := productFreeAlternatingDensityTendsToZero_holds (1 / 10) (by norm_num)
  exact ⟨N, fun n hn => hN (n + 3) (by omega) (zeroToOne n) (zeroToOne_isProductFree n)⟩

/-- Contrapositive form: for every `ε > 0`, once `n` is large, every subset `P` of `Aₙ` with
`|P| > ε |Aₙ|` contains `x`, `y` and `x * y`. -/
theorem exists_mul_mem_of_lt_ncard (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n, N ≤ n →
    ∀ P : Set (alternatingGroup (Fin n)), ε * Nat.card (alternatingGroup (Fin n)) < P.ncard →
      ∃ x ∈ P, ∃ y ∈ P, x * y ∈ P := by
  obtain ⟨N, hN⟩ := productFreeAlternatingDensityTendsToZero_holds ε hε
  refine ⟨N, fun n hn P hP => ?_⟩
  by_contra h
  exact (not_le.mpr hP) (hN n hn P fun x hx y hy hxy => h ⟨x, hx, y, hy, hxy⟩)

end MathlibExtTest.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259
