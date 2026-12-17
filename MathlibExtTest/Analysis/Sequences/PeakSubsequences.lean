/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.PeakSubsequences
import Mathlib.Order.OrderIsoNat

/-! # Tests of subsequence extraction at peaks and on a peak-free tail -/

open Filter Topology Set Subsequence

namespace PeakSubsequencesTest

private def wave (n : ℕ) : ℝ := if Even n then 0 else 1

private lemma wave_le_one (n : ℕ) : wave n ≤ 1 := by
  unfold wave; split <;> norm_num

-- For the alternating sequence, a selector of peaks picks only ones, not just a
-- nonincreasing sequence which might include zeros.
example : ∃ i : ℕ → ℕ, StrictMono i ∧ Antitone (wave ∘ i) ∧ ∀ n, wave (i n) = 1 := by
  have peaks : ∃ᶠ n in atTop, ∀ m ≥ n, wave m ≤ wave n := by
    apply frequently_atTop.mpr
    intro N
    refine ⟨2 * N + 1, by omega, fun m _ ↦ ?_⟩
    simpa [wave] using wave_le_one m
  obtain ⟨i, hi, hpeak, ha⟩ := exists_antitone_subsequence_of_frequent_tail_max peaks
  refine ⟨i, hi, ha, fun n ↦ le_antisymm (wave_le_one _) ?_⟩
  have hl := hpeak n (2 * i n + 1) (by omega)
  simpa [wave] using hl

-- A prescribed nonzero starting index must be retained, not merely exceeded.
example : ∃ i : ℕ → ℕ, i 0 = 7 ∧ StrictMono i ∧ StrictMono (id ∘ i) := by
  apply exists_strictMono_subsequence_from_of_no_tail_max (x := id)
  intro n _ hn
  have h : n + 1 ≤ n := hn (n + 1) (Nat.le_succ _)
  omega

-- Equal values do not invalidate extraction; the index map is strict but the values need not be.
example : ∃ i : ℕ → ℕ, StrictMono i ∧
    (Monotone ((fun _ : ℕ ↦ (3 : ℤ)) ∘ i) ∨ Antitone ((fun _ : ℕ ↦ (3 : ℤ)) ∘ i)) ∧
    ¬ StrictMono ((fun _ : ℕ ↦ (3 : ℤ)) ∘ i) := by
  obtain ⟨i, hinc | hnoninc⟩ :=
    exists_increasing_or_nonincreasing_subseq (· < ·) (fun _ : ℕ ↦ (3 : ℤ))
  · exact False.elim ((lt_irrefl (3 : ℤ)) (hinc 0 1 zero_lt_one))
  · exact ⟨i, i.strictMono, .inr (fun _ _ _ ↦ le_rfl),
      fun hs ↦ hnoninc 0 1 zero_lt_one (hs (Nat.zero_lt_succ 0))⟩

-- The bounded extraction returns one selector that is both monotone in value and convergent.
-- Since the two-point value set is closed, the limit cannot be an intermediate point.
example : ∃ (i : ℕ → ℕ) (a : ℝ), StrictMono i ∧ (a = 0 ∨ a = 1) ∧
    (Monotone (wave ∘ i) ∨ Antitone (wave ∘ i)) ∧ Tendsto (wave ∘ i) atTop (𝓝 a) := by
  have hmem (n : ℕ) : wave n ∈ ({0, 1} : Set ℝ) := by unfold wave; split <;> simp
  have hfinite : ({0, 1} : Set ℝ).Finite := by simp
  have hb := hfinite.isBounded.subset (range_subset_iff.mpr hmem)
  obtain ⟨i, a, hi, hm, ha⟩ := exists_monotone_convergent_subsequence_of_bounded hb
  have hlim := hfinite.isClosed.mem_of_tendsto ha (.of_forall fun n ↦ hmem (i n))
  exact ⟨i, a, hi, by simpa using hlim, hm, ha⟩

end PeakSubsequencesTest
