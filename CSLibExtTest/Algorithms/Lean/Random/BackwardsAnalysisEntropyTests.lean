/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.BackwardsAnalysisEntropy

/-!
# Tests for backwards-analysis entropy

The tests check the prefix API on a swap, a one-element insertion law at the optimal bound,
and a normalized cost that rules out efficiency factor one for a fixed two-element order.
A point mass on a larger permutation space also exercises the positive entropy threshold.
-/

open Cslib.Algorithms.Lean.BackwardsAnalysis
open scoped BigOperators

set_option maxHeartbeats 150000

private theorem swap_prefix : prefixSet (Equiv.swap (0 : Fin 3) 2) 1 = {2} := by decide

private theorem zero_prefix : prefixSet (Equiv.swap (0 : Fin 3) 2) 0 = ∅ := by decide

private theorem saturated_prefix : prefixSet (Equiv.swap (0 : Fin 3) 2) 4 = Finset.univ := by decide

private theorem swap_mem_prefix : (2 : Fin 3) ∈ prefixSet (Equiv.swap (0 : Fin 3) 2) 1 :=
  (mem_prefixSet _ _ _).mpr (by decide)

private theorem swap_notMem_prefix : (0 : Fin 3) ∉ prefixSet (Equiv.swap (0 : Fin 3) 2) 1 := by
  intro h
  have hpos := (mem_prefixSet _ _ _).mp h
  exact (by decide : ¬ ((Equiv.swap (0 : Fin 3) 2).symm 0).val < 1) hpos

private theorem swap_card_prefix : (prefixSet (Equiv.swap (0 : Fin 3) 2) 2).card = 2 :=
  card_prefixSet _ _ (by decide)

private theorem swap_erase_prefix : (prefixSet (Equiv.swap (0 : Fin 3) 2) 2).erase 1 = {2} :=
  (erase_prefixSet (Equiv.swap (0 : Fin 3) 2) 1).trans (by decide)

private theorem sum_pure {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ, ((PMF.pure π) σ).toReal * f σ) = f π := by
  rw [Finset.sum_eq_single π]
  · simp [PMF.pure_apply]
  · intro σ _ hne
    simp [PMF.pure_apply, hne]
  · simp

-- The unique order on one element charges exactly the cost on its singleton prefix.
private theorem singleton_efficient : BackwardsEfficient (PMF.pure (Equiv.refl (Fin 1))) 1 := by
  rw [backwardsEfficient_iff]
  intro c _ hnormalize
  have hprefix : prefixSet (Equiv.refl (Fin 1)) 1 = {0} := by decide
  rw [sum_pure, Fin.sum_univ_one]
  change c 0 (prefixSet (Equiv.refl (Fin 1)) 1) ≤ _
  rw [hprefix]
  simpa using hnormalize {0}

private theorem singleton_factor_lower_bound : (1 : ℝ) ≤ 1 :=
  singleton_efficient.one_le (by decide)

private theorem singleton_entropy : (⌊(1 : ℝ) / (48 * 1)⌋ : ℝ) ≤
    InformationTheory.shannonEntropy (PMF.pure (Equiv.refl (Fin 1))) * Real.log 2 := by
  simpa only [Nat.cast_one] using floor_div_le_shannonEntropy singleton_efficient

-- The empty ground set admits factor zero, including when expressed as real weights.
private theorem empty_weights_entropy : (⌊(0 : ℝ) / (48 * 0)⌋ : ℝ) ≤
    ∑ _ : Equiv.Perm (Fin 0), Real.negMulLog 1 := by
  simpa only [Nat.cast_zero] using
    floor_div_le_entropy_of_weights (n := 0) (α := 0) (fun _ => 1)
      (fun _ => zero_le_one) (by simp) (by simp)

-- Charge the full singleton cost, then charge only element 1 on the full set.
-- The fixed identity order pays 3, exceeding the budget of 2 at factor one.
private theorem fixed_order_not_one_efficient :
    ¬ BackwardsEfficient (PMF.pure (Equiv.refl (Fin 2))) 1 := by
  intro heff
  let c : Fin 2 → Finset (Fin 2) → ℝ :=
    fun x Y => if Y.card = 1 then 1 else if x = 1 then (Y.card : ℝ) else 0
  have hnonneg (Y) (x) : 0 ≤ c x Y := by
    dsimp [c]
    split_ifs <;> positivity
  have hnormalize (Y : Finset (Fin 2)) : ∑ x ∈ Y, c x Y ≤ (Y.card : ℝ) := by
    by_cases hY : Y.card = 1
    · simp [c, hY]
    · simp only [c, hY, ite_false, Finset.sum_ite_eq']
      split_ifs
      · rfl
      · positivity
  have h := (backwardsEfficient_iff _ _).mp heff c (fun Y x _ => hnonneg Y x) hnormalize
  have hfirst : prefixSet (Equiv.refl (Fin 2)) 1 = {0} := by decide
  have hfull : prefixSet (Equiv.refl (Fin 2)) 2 = Finset.univ := by decide
  rw [sum_pure, Fin.sum_univ_two] at h
  change c 0 (prefixSet (Equiv.refl (Fin 2)) 1) +
    c 1 (prefixSet (Equiv.refl (Fin 2)) 2) ≤ _ at h
  rw [hfirst, hfull] at h
  norm_num [c] at h

-- At n = 48 and α = 1 the floor is one, so a zero-entropy law cannot meet the hypothesis.
private theorem fixed_large_order_not_one_efficient :
    ¬ BackwardsEfficient (PMF.pure (Equiv.refl (Fin 48))) 1 := by
  intro heff
  have h := floor_div_le_shannonEntropy heff
  rw [InformationTheory.shannonEntropy_pure, zero_mul, mul_one] at h
  have hfloor : (⌊((48 : ℕ) : ℝ) / 48⌋ : ℝ) = 1 := by
    rw [Nat.cast_ofNat, div_self (by norm_num : (48 : ℝ) ≠ 0), Int.floor_one, Int.cast_one]
  rw [hfloor] at h
  exact (not_le_of_gt zero_lt_one) h
