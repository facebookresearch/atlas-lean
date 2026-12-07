/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.UniversalHittingSet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for universal hitting sets and the forbidden-word set

Concrete checks, by unfolding the definitions, of substrings, hitting, universal hitting sets,
de Bruijn arcs and walks, relative sizes, runs of a letter, the forbidden-word set and its run
length. The running example is the set `A` of binary `2`-mers other than `10`.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.UniversalHittingSet

open MetaMathlibExt.UniversalHittingSet

/-- The binary `2`-mers other than `10`: `00`, `01` and `11`. -/
def A : Set (Fin 2 → Bool) := {x | x 0 = false ∨ x 1 = true}

/-! ### Substrings and hitting -/

example : kmerAt (k := 2) ![5, 6, 7, 8] 1 (by norm_num) = ![6, 7] := by decide

example : kmerAt (k := 2) ![5, 6, 7, 8] 1 (by norm_num) ≠ ![5, 6] := by decide

example : Hits ({![6, 7]} : Set (Fin 2 → ℕ)) ![5, 6, 7, 8] :=
  ⟨1, by norm_num, Set.mem_singleton_iff.2 (by decide)⟩

example : ¬ Hits ({![7, 6]} : Set (Fin 2 → ℕ)) ![5, 6, 7, 8] := by
  rintro ⟨i, hi, h⟩
  have h' := Set.mem_singleton_iff.1 h
  have hi2 : i ≤ 2 := by omega
  interval_cases i <;> revert h' <;> decide +revert

/-- Every binary string of length `3` contains `00`, `01` or `11`. -/
theorem isUniversalHittingSet_A : IsUniversalHittingSet A 3 := by
  intro s
  by_cases h : s 0 = false ∨ s 1 = true
  · exact ⟨0, by norm_num, by simpa [A, kmerAt] using h⟩
  · refine ⟨1, by norm_num, Or.inl ?_⟩
    simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at h
    simpa [kmerAt] using h.2

/-- The string `10` avoids `A`. -/
theorem not_isUniversalHittingSet_A : ¬ IsUniversalHittingSet A 2 := by
  intro h
  obtain ⟨i, hi, hm⟩ := h ![true, false]
  obtain rfl : i = 0 := by omega
  simp [A, kmerAt] at hm

/-! ### Arcs and walks of the de Bruijn graph -/

example : IsDeBruijnArc (![0, 1, 2] : Fin 3 → ℕ) ![1, 2, 5] := by unfold IsDeBruijnArc; decide

example : ¬ IsDeBruijnArc (![0, 1, 2] : Fin 3 → ℕ) ![2, 1, 5] := by unfold IsDeBruijnArc; decide

example : IsDeBruijnWalk (l := 2) (![![0, 1], ![1, 2]] : Fin 2 → Fin 2 → ℕ) := by
  intro i hi j hj
  obtain rfl : i = 0 := by omega
  obtain ⟨j, hj'⟩ := j
  obtain rfl : j = 0 := by simp only at hj; omega
  rfl

example : ¬ IsDeBruijnWalk (l := 2) (![![0, 1], ![2, 2]] : Fin 2 → Fin 2 → ℕ) := by
  intro h
  have := h 0 (by norm_num) 0 (by norm_num)
  revert this
  decide

/-- Every walk of two vertices meets `A`. -/
theorem hitsWalks_A : HitsWalks A 2 := by
  intro v hv
  have harc : v 1 0 = v 0 1 := hv 0 (by norm_num) 0 (by norm_num)
  by_cases h : v 0 0 = false ∨ v 0 1 = true
  · exact ⟨0, h⟩
  · refine ⟨1, Or.inl ?_⟩
    simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at h
    rw [harc, h.2]

/-- The one-vertex walk `10` avoids `A`. -/
theorem not_hitsWalks_A : ¬ HitsWalks A 1 := by
  intro h
  obtain ⟨i, hi⟩ := h (fun _ => ![true, false]) (fun i hi => absurd hi (by omega))
  simp [A] at hi

/-- The empty walk has no vertex, so no set meets every walk of `0` vertices. -/
example : ¬ HitsWalks A 0 := by
  intro h
  obtain ⟨i, -⟩ := h Fin.elim0 (fun i hi => absurd hi (by omega))
  exact i.elim0

/-! ### Relative size -/

theorem ncard_A : A.ncard = 3 := by
  rw [show A = ↑(Finset.univ.filter (fun x : Fin 2 → Bool => x 0 = false ∨ x 1 = true)) by
    ext x; simp [A], Set.ncard_coe_finset]
  decide

/-- `A` has three of the four binary `2`-mers. -/
theorem relativeSize_A : relativeSize A = 3 / 4 := by
  rw [relativeSize, ncard_A, Fintype.card_bool]
  norm_num

example : relativeSize A ≠ 1 / 2 := by
  rw [relativeSize_A]
  norm_num

example : IsRelativeSizeUHS A (3 / 4) 2 := ⟨relativeSize_A, hitsWalks_A⟩

example : ¬ IsRelativeSizeUHS A (3 / 4) 1 := fun h => not_hitsWalks_A h.2

example : ¬ IsRelativeSizeUHS A (1 / 2) 2 := fun h => by
  have := h.1
  rw [relativeSize_A] at this
  norm_num at this

example : ¬ IsRelativeSizeUHS A 1 2 := fun h => by
  have := h.1
  rw [relativeSize_A] at this
  norm_num at this

/-! ### Runs and the forbidden-word set -/

example : HasRunAt false 2 ![true, false, false, true] 1 := by unfold HasRunAt; decide

example : ¬ HasRunAt false 2 ![true, false, false, true] 0 := by unfold HasRunAt; decide

example : ¬ HasRunAt false 2 ![true, false, false, true] 3 := by unfold HasRunAt; decide

example : ContainsRun false 2 ![true, false, false, true] := ⟨1, by unfold HasRunAt; decide⟩

example : ¬ ContainsRun false 2 ![false, true, false, true] := by
  rintro ⟨c, hc⟩
  have := hc.1
  have hc2 : c ≤ 2 := by omega
  unfold HasRunAt at hc
  interval_cases c <;> revert hc <;> decide

example : ![false, false, true, true] ∈ forbiddenWordSet false 2 4 :=
  Or.inl (by unfold HasRunAt; decide)

example : ![true, false, true, false] ∈ forbiddenWordSet false 2 4 := by
  refine Or.inr ?_
  rintro ⟨c, hc⟩
  have := hc.1
  have hc2 : c ≤ 2 := by omega
  unfold HasRunAt at hc
  interval_cases c <;> revert hc <;> decide

example : ![true, false, false, true] ∉ forbiddenWordSet false 2 4 := by
  rintro (h | h)
  · unfold HasRunAt at h
    revert h
    decide
  · exact h ⟨1, by unfold HasRunAt; decide⟩

/-- For `σ = 2` and `w = 16`, `16 / ln 16 = 4 / ln 2` lies in `(4, 8)`, so
`d = ⌊log₂ (16 / ln 16)⌋ - 1 = 1`. -/
theorem forbiddenRunLength_two_sixteen : forbiddenRunLength 2 16 = 1 := by
  have hlt : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hgt : 1 / 2 < Real.log 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at this
    linarith
  have hlog : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h2pos : 0 < Real.log 2 := by linarith
  have hpos : (0 : ℝ) < ((16 : ℕ) : ℝ) / Real.log ((16 : ℕ) : ℝ) := by
    rw [hlog]
    positivity
  have hfl : ⌊Real.logb ((2 : ℕ) : ℝ) (((16 : ℕ) : ℝ) / Real.log ((16 : ℕ) : ℝ))⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) (by
      rw [hlog, le_div_iff₀ (by positivity)]
      norm_num
      linarith))]
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, hlog, le_div_iff₀ (by positivity)]
      norm_num
      linarith
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, hlog, div_lt_iff₀ (by positivity)]
      norm_num
      linarith
  rw [forbiddenRunLength, hfl]

example : forbiddenRunLength 2 16 ≠ 2 := by
  rw [forbiddenRunLength_two_sixteen]
  norm_num

/-- For `w = 1`, `Real.log 1 = 0` and `1 / 0 = 0`, so the run length is `0`. -/
example : forbiddenRunLength 2 1 = 0 := by
  simp [forbiddenRunLength]

end MathlibExtTest.Combinatorics.Words.UniversalHittingSet
