/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import CSLibExt.Bioinformatics.Motifs.LookaheadScoring

/-!
# Tests for lookahead scoring

The worked example of the source: the PSSM of length `2` over `{a, c}` (here `false < true`)
with `M(0, a) = 1`, `M(0, c) = 3`, `M(1, a) = 3`, `M(1, c) = 2`, the threshold `6`, and the text
`caaaaccacac`, whose matches are at `0`, `6` and `8`. The intermediate thresholds are `3` and
`6`; the windows `ca`, `aa` and `cc` pass both, neither and only the first depth. The ESA tables
are evaluated with `#guard` (`suffixArray` is built on well-founded `List.mergeSort`), and the
skip chain from rank `1` follows `skp[1] = 2`, `skp[2] = 3`, `skp[3] = 6` as in the source.
-/

namespace Cslib.Bioinformatics.Motifs.PWM.LookaheadTest

open Finset GoodWord Lookahead Cslib.Algorithms.Lean Cslib.Algorithms.Lean.SuffixArray
  MathlibExt.Probability.FiniteDist

private noncomputable def M : Fin 2 → Bool → ℝ :=
  ![fun b => if b then 3 else 1, fun b => if b then 2 else 3]

private lemma univ_bool : (univ : Finset Bool) = {false, true} := by decide

private lemma threshold_zero : intermediateThreshold M 6 0 = 3 := by
  rw [intermediateThreshold, show remaining (0 : Fin 2).succ = {1} by decide]
  norm_num [best, univ_bool, M, sup'_insert, sup'_singleton]

private lemma threshold_one : intermediateThreshold M 6 1 = 6 := by
  rw [intermediateThreshold, show remaining (1 : Fin 2).succ = ∅ by decide]
  simp [best]

private lemma prefixScore_zero (w : Fin 2 → Bool) : prefixScore M w 0 = M 0 (w 0) := by
  rw [prefixScore, show (univ.filter fun h : Fin 2 => h ≤ 0) = {0} by decide, sum_singleton]

private lemma prefixScore_one (w : Fin 2 → Bool) :
    prefixScore M w 1 = M 0 (w 0) + M 1 (w 1) := by
  rw [prefixScore, show (univ.filter fun h : Fin 2 => h ≤ 1) = univ by decide, Fin.sum_univ_two]

/-- The intermediate thresholds of the example. -/
example : intermediateThreshold M 6 0 = 3 ∧ intermediateThreshold M 6 1 = 6 :=
  ⟨threshold_zero, threshold_one⟩

private lemma passDepth_ca : passDepth M 6 ![true, false] = 2 := by
  rw [passDepth, passDepthFrom, passDepthFrom, passDepthFrom]
  simp only [show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, lt_irrefl,
    ↓reduceDIte, zero_add, Nat.reduceAdd]
  rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl,
    threshold_zero, threshold_one, prefixScore_zero, prefixScore_one]
  norm_num [M]

private lemma passDepth_aa : passDepth M 6 ![false, false] = 0 := by
  rw [passDepth, passDepthFrom]
  simp only [show (0 : ℕ) < 2 by norm_num, ↓reduceDIte]
  rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, threshold_zero, prefixScore_zero]
  norm_num [M]

private lemma passDepth_cc : passDepth M 6 ![true, true] = 1 := by
  rw [passDepth, passDepthFrom, passDepthFrom]
  simp only [show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceDIte,
    zero_add]
  rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl,
    threshold_zero, threshold_one, prefixScore_zero, prefixScore_one]
  norm_num [M]

private lemma textWindow_two (a b : Bool) (j : Fin ([a, b].length + 1 - 2)) :
    textWindow (m := 2) [a, b] j = ![a, b] := by
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by simp at hj; omega
  funext h
  fin_cases h <;> rfl

private lemma laSearch_two (a b : Bool) :
    (laSearch M 6 [a, b]).ret = (if (6 : ℝ) ≤ score M ![a, b] then [0] else []) ∧
      (laSearch M 6 [a, b]).time = min 2 (passDepth M 6 ![a, b] + 1) := by
  obtain ⟨h1, h2, -⟩ := (intermediate_thresholds_pssm_search (β := Bool) M 6).2.1 [a, b]
  refine ⟨?_, ?_⟩
  · rw [h1, matchList, show List.range ([a, b].length + 1 - 2) = [0] from rfl,
      List.filter_singleton]
    by_cases h : (6 : ℝ) ≤ score M ![a, b]
    · have hm : IsMatch M 6 [a, b] 0 := ⟨⟨0, by simp⟩, rfl, by rw [textWindow_two]; exact h⟩
      simp [hm, h]
    · have hm : ¬IsMatch M 6 [a, b] 0 := by
        rintro ⟨j, -, hj⟩
        rw [textWindow_two] at hj
        exact h hj
      simp [hm, h]
  · rw [h2, Finset.sum_eq_single_of_mem ⟨0, by simp⟩ (mem_univ _) fun j _ hj => absurd (Fin.ext
      (by have := j.isLt; simp only [List.length_cons, List.length_nil] at this ⊢
          omega)) hj,
      textWindow_two]

/-- LAsearch reports the matching window `ca` after evaluating both positions, stops on `aa`
after the first position, and rejects `cc` after evaluating both. -/
example : (laSearch M 6 [true, false]).ret = [0] ∧ (laSearch M 6 [true, false]).time = 2 ∧
    (laSearch M 6 [false, false]).ret = [] ∧ (laSearch M 6 [false, false]).time = 1 ∧
    (laSearch M 6 [true, true]).ret = [] ∧ (laSearch M 6 [true, true]).time = 2 := by
  obtain ⟨h1, h2⟩ := laSearch_two true false
  obtain ⟨h3, h4⟩ := laSearch_two false false
  obtain ⟨h5, h6⟩ := laSearch_two true true
  rw [h1, h2, h3, h4, h5, h6, passDepth_ca, passDepth_aa, passDepth_cc]
  norm_num [score, Fin.sum_univ_two, M]

/-- A text shorter than the PSSM has no window: nothing is reported and nothing is evaluated. -/
example : (laSearch M 6 [true]).ret = [] ∧ (laSearch M 6 [true]).time = 0 := by
  obtain ⟨h1, h2, -⟩ := (intermediate_thresholds_pssm_search (β := Bool) M 6).2.1 [true]
  rw [h1, h2]
  simp [matchList]

/-- ESAsearch on the empty text reports nothing. -/
example : esaSearch M 6 [] = [] := by
  rw [esaSearch, esaSearchFrom]
  simp

/-! The enhanced suffix array of `caaaaccacac` (no sentinel). -/

private def text : List Bool := [true, false, false, false, false, true, true, false, true, false,
  true]

#guard suffixArray text == [1, 2, 3, 9, 7, 4, 10, 0, 8, 6, 5]
#guard (List.range 11).map (esaLcp text) == [0, 3, 2, 1, 2, 2, 0, 1, 2, 3, 1]
#guard (List.range 11).map (skipTable text) == [11, 2, 3, 6, 6, 6, 11, 11, 10, 10, 11]
-- After `aa…` fails at depth `0` at rank `0`, the chain `1 → 2 → 3 → 6` skips every suffix
-- starting with `a`; after `cc…` fails at depth `1` at the last rank, nothing is left.
#guard skipChain text 1 1 == 6
#guard skipChain text 2 11 == 11
#guard skipChain text 2 1 == 3

/-! Alphabet reduction: purines `A, G` to `true`, pyrimidines `C, T` to `false`. -/

private noncomputable def purine : Fin 4 → Bool := ![true, false, true, false]

private lemma purine_surjective : Function.Surjective purine := by
  intro b; cases b
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

private noncomputable def column : Fin 1 → Fin 4 → ℝ := fun _ => ![1, 2, 5, 0]

/-- The reduced matrix takes the maximum over each class: `max(1, 5)` and `max(2, 0)`. -/
example : reducedPSSM column purine purine_surjective 0 true = 5 ∧
    reducedPSSM column purine purine_surjective 0 false = 2 := by
  constructor
  · refine le_antisymm (sup'_le _ _ fun a ha => ?_)
      (le_sup' (column 0) (by decide : (2 : Fin 4) ∈ _))
    simp only [mem_filter, mem_univ, true_and] at ha
    fin_cases a <;> simp_all [purine, column]
  · refine le_antisymm (sup'_le _ _ fun a ha => ?_)
      (le_sup' (column 0) (by decide : (1 : Fin 4) ∈ _))
    simp only [mem_filter, mem_univ, true_and] at ha
    fin_cases a <;> simp_all [purine, column]

/-! Score distributions of a one-position integer PSSM with scores `1, 3`. -/

private def intCol : Fin 1 → Bool → ℤ := fun _ b => if b then 3 else 1

private noncomputable def half : Bool → ℝ := fun _ => 1 / 2

private lemma half_dist : IsDist half := ⟨fun _ => by norm_num [half], by
  norm_num [half, Fintype.sum_bool]⟩

private theorem sum_one (f : (Fin 1 → Bool) → ℝ) :
    ∑ u, f u = f (fun _ => true) + f (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp f, Fintype.sum_bool]
  rfl

private lemma tail_eq (t : ℤ) : ∑ w with t ≤ score intCol w, bgLik half w =
    (if t ≤ 3 then 1 / 2 else 0) + (if t ≤ 1 then 1 / 2 else 0) := by
  rw [sum_filter, sum_one]
  simp [score, bgLik, intCol, half]

/-- The restricted distribution for the threshold `2` keeps the score `3` and drops `1`. -/
example : restrictedDist half intCol 2 3 = 1 / 2 ∧ restrictedDist half intCol 2 1 = 0 := by
  have h := (intermediate_thresholds_pssm_search (m := 1) (α := Bool) (β := Bool)
    (fun _ _ => (0 : ℝ)) 0).2.2.2.2.2.2.1
  rw [h, h, sum_filter, sum_one]
  norm_num [score, bgLik, intCol, half]

/-- For `π = 1/2` the threshold is `2`, the least `t` with `P(sc ≥ t) ≤ 1/2`. -/
example : pValueThreshold half intCol (1 / 2) = 2 := by
  have h := ((intermediate_thresholds_pssm_search (m := 1) (α := Bool) (β := Bool)
    (fun _ _ => (0 : ℝ)) 0).2.2.2.2.2.2.2.1 intCol half half_dist (1 / 2) (by norm_num)).2 (by norm_num)
  refine h.unique ⟨?_, fun t ht => ?_⟩
  · change ∑ w with 2 ≤ score intCol w, bgLik half w ≤ 1 / 2
    rw [tail_eq]; norm_num
  · change ∑ w with t ≤ score intCol w, bgLik half w ≤ 1 / 2 at ht
    rw [tail_eq] at ht
    by_contra hlt
    have : t ≤ 1 := by omega
    simp only [show t ≤ 3 by omega, this, ↓reduceIte] at ht
    norm_num at ht

/-- Lemma 1 needs `m ≥ 1`: for `m = 0` and `th = 1` every prefix condition holds vacuously,
but the empty word scores `0 < 1`. -/
example : ¬((∀ d : Fin 0, intermediateThreshold (fun (_ : Fin 0) (_ : Bool) => (0 : ℝ)) 1 d ≤
      prefixScore (fun (_ : Fin 0) (_ : Bool) => (0 : ℝ)) Fin.elim0 d) ↔
    (1 : ℝ) ≤ score (fun (_ : Fin 0) (_ : Bool) => (0 : ℝ)) Fin.elim0) := by
  simp [score]

end Cslib.Bioinformatics.Motifs.PWM.LookaheadTest

/--
info: 'Cslib.Bioinformatics.Motifs.PWM.Lookahead.intermediate_thresholds_pssm_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Bioinformatics.Motifs.PWM.Lookahead.intermediate_thresholds_pssm_search
