/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryFactorReduction
import MathlibExt.Combinatorics.PaperfoldingReducedComplexity

open InfiniteWord MathlibExt.Combinatorics.ReducedComplexitiesWanted

private def lengthNineReductions : List (List Bool) :=
  [[false, true, false, true], [false, true, false, true, false],
    [true, false, true, false, true], [true, false, true, false, true, false]]

-- These starts witness that all four candidates occur.
private theorem selected_reductions :
    [3, 0, 2, 11].map (fun i => redWord (factorList paperfoldingSeq 9 i)) =
      lengthNineReductions := by
  have h0 : paperfoldingSeq 0 = false := paperfoldingSeq_even 0
  have h1 : paperfoldingSeq 1 = false := (paperfoldingSeq_odd 0).trans h0
  have h2 : paperfoldingSeq 2 = true := paperfoldingSeq_even 1
  have h3 : paperfoldingSeq 3 = false := (paperfoldingSeq_odd 1).trans h1
  have h4 : paperfoldingSeq 4 = false := paperfoldingSeq_even 2
  have h5 : paperfoldingSeq 5 = true := (paperfoldingSeq_odd 2).trans h2
  have h6 : paperfoldingSeq 6 = true := paperfoldingSeq_even 3
  have h7 : paperfoldingSeq 7 = false := (paperfoldingSeq_odd 3).trans h3
  have h8 : paperfoldingSeq 8 = false := paperfoldingSeq_even 4
  have h9 : paperfoldingSeq 9 = false := (paperfoldingSeq_odd 4).trans h4
  have h10 : paperfoldingSeq 10 = true := paperfoldingSeq_even 5
  have h11 : paperfoldingSeq 11 = true := (paperfoldingSeq_odd 5).trans h5
  have h12 : paperfoldingSeq 12 = false := paperfoldingSeq_even 6
  have h13 : paperfoldingSeq 13 = true := (paperfoldingSeq_odd 6).trans h6
  have h14 : paperfoldingSeq 14 = true := paperfoldingSeq_even 7
  have h15 : paperfoldingSeq 15 = false := (paperfoldingSeq_odd 7).trans h7
  have h16 : paperfoldingSeq 16 = false := paperfoldingSeq_even 8
  have h17 : paperfoldingSeq 17 = false := (paperfoldingSeq_odd 8).trans h8
  have h18 : paperfoldingSeq 18 = true := paperfoldingSeq_even 9
  have h19 : paperfoldingSeq 19 = false := (paperfoldingSeq_odd 9).trans h9
  simp only [List.map_cons, List.map_nil, redWord_factorList_eq_destutter]
  rw [show List.range' 3 9 = [3, 4, 5, 6, 7, 8, 9, 10, 11] by decide,
    show List.range' 0 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,
    show List.range' 2 9 = [2, 3, 4, 5, 6, 7, 8, 9, 10] by decide,
    show List.range' 11 9 = [11, 12, 13, 14, 15, 16, 17, 18, 19] by decide]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19]
  decide

-- Four rounds of the public recurrences fill every position except residue 15 modulo 16.
-- All the filled positions depend only on the position modulo 32.
private def filledLetter (i : ℕ) (gap : Bool) : Bool :=
  let r := i % 32
  if r % 2 = 0 then decide (r % 4 = 2)
  else if r % 4 = 1 then decide (r % 8 = 5)
  else if r % 8 = 3 then decide (r % 16 = 11)
  else if r % 16 = 7 then decide (r = 23)
  else gap

private theorem paperfolding_eq_filledLetter (i : ℕ) (gap : Bool)
    (hgap : i % 16 = 15 → paperfoldingSeq i = gap) :
    paperfoldingSeq i = filledLetter i gap := by
  simp only [filledLetter]
  split
  · conv_lhs => rw [show i = 2 * (i / 2) by omega, paperfoldingSeq_even]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    omega
  · split
    · conv_lhs => rw [show i = 2 * (2 * (i / 4)) + 1 by omega,
        paperfoldingSeq_odd, paperfoldingSeq_even]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      omega
    · split
      · conv_lhs => rw [show i = 2 * (2 * (2 * (i / 8)) + 1) + 1 by omega,
          paperfoldingSeq_odd, paperfoldingSeq_odd, paperfoldingSeq_even]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        omega
      · split
        · conv_lhs => rw [show i = 2 * (2 * (2 * (2 * (i / 16)) + 1) + 1) + 1 by omega,
            paperfoldingSeq_odd, paperfoldingSeq_odd, paperfoldingSeq_odd, paperfoldingSeq_even]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          omega
        · exact hgap (by omega)

private def lengthNineTemplate (r : Fin 32) (gap : Bool) : List Bool :=
  (List.range' r.val 9).map (fun i => filledLetter i gap)

-- A nine-letter window contains at most one gap. Check both possible values for it
-- at every starting residue; no classification of reductions is assumed.
private theorem every_reduction (i : ℕ) :
    redWord (factorList paperfoldingSeq 9 i) ∈ lengthNineReductions := by
  let r : Fin 32 := ⟨i % 32, by omega⟩
  let gap := paperfoldingSeq (i + (15 - i % 16))
  have hword : (List.range' i 9).map paperfoldingSeq = lengthNineTemplate r gap := by
    apply List.ext_getElem
    · simp [lengthNineTemplate]
    · intro j hj _
      have hj9 : j < 9 := by simpa using hj
      simp only [lengthNineTemplate, List.getElem_map, List.getElem_range'_1]
      rw [paperfolding_eq_filledLetter (i + j) gap (fun h => by
        have hj' : j = 15 - i % 16 := by omega
        rw [hj'])]
      simp only [filledLetter, show (i + j) % 32 = (r.val + j) % 32 by dsimp [r]; omega]
  have exhaust : ∀ (s : Fin 32) (b : Bool),
      (lengthNineTemplate s b).destutter (· ≠ ·) ∈ lengthNineReductions := by decide +kernel
  rw [redWord_factorList_eq_destutter, hword]
  exact exhaust r gap

-- Independently establish the entire range of reduced words before counting it.
example : rhoRed paperfoldingSeq 9 = 4 := by
  rw [rhoRed_eq_ncard_range]
  have hrange : Set.range (fun i => redWord (factorList paperfoldingSeq 9 i)) =
      (lengthNineReductions.toFinset : Set (List Bool)) := by
    ext w
    simp only [Set.mem_range, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩
      exact every_reduction i
    · intro hw
      have hmem : w ∈ [3, 0, 2, 11].map (fun i => redWord (factorList paperfoldingSeq 9 i)) := by
        rwa [selected_reductions]
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
      exact ⟨i, hi⟩
  rw [hrange, Set.ncard_coe_finset]
  decide

example : rhoRed paperfoldingSeq 9 = 4 :=
  rhoRed_paperfolding_eight_mul_add_one 1 (by decide)
