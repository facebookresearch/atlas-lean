/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalSetMinimizers
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for universal sets and minimizers schemes

Concrete checks of `minimizerScheme`, `IsCompatible` and `modSamplingSet` over the binary alphabet,
proved from the definitions and the base characterization `minimizerPos_eq` of the leftmost
smallest `t`-mer. The order `ord1` on `1`-mers ranks `false` before `true`.

* `minimizerScheme` selects the smallest `k`-mer (`![true, false] ↦ 1`, not the largest) and breaks
  ties to the left (`![false, false] ↦ 0`, not `1`).
* `IsCompatible {![false]} ord1` holds, while `IsCompatible {![true]} ord1` and compatibility of
  `{![false]}` with a constant order fail.
* `modSamplingSet 2 ord1` on words of length `3` contains `![true, true, false]` (smallest `1`-mer
  at `2`) and `![false, true, true]` (at `0`) but not `![true, false, true]` (at `1`).
-/

namespace DomainsTest.Biology.ComputationalBiology.UniversalSetMinimizers

open MetaMathlibExt.Words Domains.Biology.ComputationalBiology.ModMinimizer
  Domains.Biology.ComputationalBiology.UniversalSetMinimizers

@[expose] public section

/-- The order on `1`-mers ranking `false` (value `0`) before `true` (value `1`). -/
noncomputable def ord1 : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else 0

theorem ord1_nonneg (x : Fin 1 → Bool) : 0 ≤ ord1 x := by
  unfold ord1
  split_ifs <;> norm_num

theorem ord1_of_false {x : Fin 1 → Bool} (h : x 0 = false) : ord1 x = 0 := by
  simp [ord1, h]

theorem ord1_of_true {x : Fin 1 → Bool} (h : x 0 = true) : ord1 x = 1 := by
  simp [ord1, h]

/-! ### `minimizerScheme` -/

/-- In the window `10` the smallest `1`-mer `0` starts at `1`. -/
theorem minimizerScheme_tf :
    (minimizerScheme (w := 2) (k := 1) two_pos ord1 ![true, false] : ℕ) = 1 := by
  change minimizerPos ord1 (![true, false] : Fin 2 → Bool) = 1
  refine minimizerPos_eq ord1 _ 1 (by omega) (fun z hz => ?_) (fun z hz hzy => ?_)
  · rw [ord1_of_false (x := tmer (![true, false] : Fin 2 → Bool) 1 1 (by omega)) rfl]
    exact ord1_nonneg _
  · have hz0 : z = 0 := by omega
    subst hz0
    rw [ord1_of_false (x := tmer (![true, false] : Fin 2 → Bool) 1 1 (by omega)) rfl,
      ord1_of_true (x := tmer (![true, false] : Fin 2 → Bool) 1 0 hz) rfl]
    norm_num

/-- The scheme does not select the largest `1`-mer of `10`. -/
example : (minimizerScheme (w := 2) (k := 1) two_pos ord1 ![true, false] : ℕ) ≠ 0 := by
  rw [minimizerScheme_tf]
  decide

/-- In the window `00` both `1`-mers tie and the leftmost one, at `0`, is selected. -/
theorem minimizerScheme_ff :
    (minimizerScheme (w := 2) (k := 1) two_pos ord1 ![false, false] : ℕ) = 0 := by
  change minimizerPos ord1 (![false, false] : Fin 2 → Bool) = 0
  refine minimizerPos_eq ord1 _ 0 (by omega) (fun z hz => ?_) (fun z hz hzy => ?_)
  · rw [ord1_of_false (x := tmer (![false, false] : Fin 2 → Bool) 1 0 (by omega)) rfl]
    exact ord1_nonneg _
  · omega

example : (minimizerScheme (w := 2) (k := 1) two_pos ord1 ![false, false] : ℕ) ≠ 1 := by
  rw [minimizerScheme_ff]
  decide

/-! ### `IsCompatible` -/

theorem isCompatible_false : IsCompatible ({![false]} : Finset (Fin 1 → Bool)) ord1 := by
  intro x hx y hy
  rw [Finset.mem_singleton] at hx
  subst hx
  have hy0 : y 0 = true := by
    cases h0 : y 0
    · exact absurd (Finset.mem_singleton.mpr (funext fun i => by fin_cases i; exact h0)) hy
    · rfl
  rw [ord1_of_false (x := ![false]) rfl, ord1_of_true hy0]
  norm_num

theorem not_isCompatible_true : ¬ IsCompatible ({![true]} : Finset (Fin 1 → Bool)) ord1 := by
  intro h
  have := h ![true] (Finset.mem_singleton_self _) ![false] (by decide)
  rw [ord1_of_true (x := ![true]) rfl, ord1_of_false (x := ![false]) rfl] at this
  norm_num at this

/-- Compatibility is strict: a constant order is not compatible with `{![false]}`. -/
example : ¬ IsCompatible ({![false]} : Finset (Fin 1 → Bool)) (fun _ => 0) := by
  intro h
  exact lt_irrefl _ (h ![false] (Finset.mem_singleton_self _) ![true] (by decide))

/-! ### `modSamplingSet` -/

theorem minimizerPos_ttf : minimizerPos ord1 (![true, true, false] : Fin 3 → Bool) = 2 := by
  refine minimizerPos_eq ord1 _ 2 (by omega) (fun z hz => ?_) (fun z hz hzy => ?_)
  · rw [ord1_of_false (x := tmer (![true, true, false] : Fin 3 → Bool) 1 2 (by omega)) rfl]
    exact ord1_nonneg _
  · rw [ord1_of_false (x := tmer (![true, true, false] : Fin 3 → Bool) 1 2 (by omega)) rfl]
    interval_cases z
    · rw [ord1_of_true (x := tmer (![true, true, false] : Fin 3 → Bool) 1 0 hz) rfl]
      norm_num
    · rw [ord1_of_true (x := tmer (![true, true, false] : Fin 3 → Bool) 1 1 hz) rfl]
      norm_num

theorem minimizerPos_tft : minimizerPos ord1 (![true, false, true] : Fin 3 → Bool) = 1 := by
  refine minimizerPos_eq ord1 _ 1 (by omega) (fun z hz => ?_) (fun z hz hzy => ?_)
  · rw [ord1_of_false (x := tmer (![true, false, true] : Fin 3 → Bool) 1 1 (by omega)) rfl]
    exact ord1_nonneg _
  · have hz0 : z = 0 := by omega
    subst hz0
    rw [ord1_of_false (x := tmer (![true, false, true] : Fin 3 → Bool) 1 1 (by omega)) rfl,
      ord1_of_true (x := tmer (![true, false, true] : Fin 3 → Bool) 1 0 hz) rfl]
    norm_num

theorem minimizerPos_ftt : minimizerPos ord1 (![false, true, true] : Fin 3 → Bool) = 0 := by
  refine minimizerPos_eq ord1 _ 0 (by omega) (fun z hz => ?_) (fun z hz hzy => ?_)
  · rw [ord1_of_false (x := tmer (![false, true, true] : Fin 3 → Bool) 1 0 (by omega)) rfl]
    exact ord1_nonneg _
  · omega

example : (![true, true, false] : Fin 3 → Bool) ∈
    (modSamplingSet 2 ord1 : Finset (Fin 3 → Bool)) := by
  simp only [modSamplingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [minimizerPos_ttf]

example : (![false, true, true] : Fin 3 → Bool) ∈
    (modSamplingSet 2 ord1 : Finset (Fin 3 → Bool)) := by
  simp only [modSamplingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [minimizerPos_ftt]

example : (![true, false, true] : Fin 3 → Bool) ∉
    (modSamplingSet 2 ord1 : Finset (Fin 3 → Bool)) := by
  simp only [modSamplingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [minimizerPos_tft]
  decide

/-- With `w = 1` every word is in the mod-sampling set. -/
example : (![true, false, true] : Fin 3 → Bool) ∈
    (modSamplingSet 1 ord1 : Finset (Fin 3 → Bool)) := by
  simp only [modSamplingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.mod_one _

end

end DomainsTest.Biology.ComputationalBiology.UniversalSetMinimizers
