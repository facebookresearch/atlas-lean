/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.Consequences
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.TimeMComplexity
public import CSLibExt.Algorithms.Lean.DynamicProgramming.ExactSubsetSum
public import CSLibExt.Algorithms.Lean.Approximation.VertexCover
public import CSLibExt.Algorithms.Lean.Approximation.KnapsackScaling
public import CSLibExt.Algorithms.Lean.Approximation.MaxCut
public import CSLibExt.Algorithms.Lean.Approximation.MaxSatRounding
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Probability.HoeffdingBounded

/-!
# Algorithms for EconCS: lesson solutions over the existing libraries

Named solutions for the course *Algorithms for EconCS: approximation, randomization and
complexity*. They use only the existing modules imported above, from `CSLibExt` and `MathlibExt`.
The module adds no library theorem; the course notes cite these names week by week.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AtlasTeaching.AlgorithmsForEconCS

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.Karp

/-! ## Week 1: words, inputs and succinct descriptions -/

/-- The binary numeral of `2 ^ k` has `k + 1` bits. -/
theorem week1_numeral_length (k : ℕ) : (Computability.encodeNat (2 ^ k)).length = k + 1 := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_pow]

/-- The self-delimited binary numeral of `2 ^ k` has `2k + 3` bits. -/
theorem week1_framed_length (k : ℕ) :
    (delimit (Computability.encodeNat (2 ^ k))).length = 2 * k + 3 := by
  rw [length_delimit, week1_numeral_length]
  ring

/-- The description "bit `b`, then the framed numeral of `2 ^ k`" has `2k + 4` bits, while the run
it describes has `2 ^ k` bits, and the unary numeral of `2 ^ k` has `2 ^ k` bits. -/
theorem week1_description_vs_run (b : Bool) (k : ℕ) :
    (b :: delimit (Computability.encodeNat (2 ^ k))).length = 2 * k + 4 ∧
      (List.replicate (2 ^ k) b).length = 2 ^ k ∧
      (Computability.unaryEncodeNat (2 ^ k)).length = 2 ^ k := by
  refine ⟨?_, List.length_replicate, Computability.unary_decode_encode_nat _⟩
  rw [List.length_cons, week1_framed_length]

/-- Exercise 1: the count `8` is `0001`, least significant bit first, and expands to eight bits;
the empty numeral is framed as a single `0`. -/
theorem week1_decode_eight :
    Computability.encodeNat 8 = [false, false, false, true] ∧
      Computability.decodeNat [false, false, false, true] = 8 ∧
      (List.replicate 8 true).length = 8 ∧
      delimit (Computability.encodeNat 0) = [false] := by
  refine ⟨by decide, by decide, List.length_replicate, rfl⟩

/-- Exercise 2: expansion preserves length in neither direction. A run of one bit has a 4-bit
description; a run of sixteen bits has a 12-bit description. -/
theorem week1_both_directions :
    (true :: delimit (Computability.encodeNat 1)).length = 4 ∧ (List.replicate 1 true).length = 1 ∧
      (true :: delimit (Computability.encodeNat 16)).length = 12 ∧
      (List.replicate 16 true).length = 16 := by
  decide

/-- Exercise 1: the empty word is the run of length `0` of either bit, so it has two
descriptions; descriptions are not unique. -/
theorem week1_empty_either_bit :
    List.replicate 0 true = List.replicate 0 false ∧
      (true :: delimit (Computability.encodeNat 0)) ≠
        (false :: delimit (Computability.encodeNat 0)) := by
  decide

/-- There are `2 ^ L - 1` binary words of length less than `L`. -/
theorem week1_shorter_words (L : ℕ) : ∑ j ∈ Finset.range L, 2 ^ j = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega

/-- The binary words of length less than `m`, as a type: a length `k < m` and a word of length
`k`. -/
abbrev ShortWord (m : ℕ) := Σ k : Fin m, (Fin k.val → Bool)

theorem card_shortWord (m : ℕ) : Fintype.card (ShortWord m) = 2 ^ m - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) m]
  exact week1_shorter_words m

/-- Counting descriptions: for any decoder that reads words of length less than `m` (and may be
undefined on some of them), at most `2 ^ m - 1` objects have a description. -/
theorem card_describable_le {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (dec : ShortWord m → Option α) :
    (Finset.univ.filter fun y => ∃ d, dec d = some y).card ≤ 2 ^ m - 1 := by
  calc (Finset.univ.filter fun y => ∃ d, dec d = some y).card
      ≤ (Finset.univ.image dec).card := by
        apply Finset.card_le_card_of_injOn some
        · intro y hy
          obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hy).2
          exact Finset.mem_image.2 ⟨d, Finset.mem_univ _, hd⟩
        · exact Option.some_injective _ |>.injOn
    _ ≤ (Finset.univ : Finset (ShortWord m)).card := Finset.card_image_le
    _ = 2 ^ m - 1 := by rw [Finset.card_univ, card_shortWord]

/-- Exercise 2: for every decoder from shorter binary words, partial or not, some word of length
`L` has no shorter description; for `L = 0` the only word, the empty one, has none. -/
theorem week1_incompressible (L : ℕ) (dec : ShortWord L → Option (Fin L → Bool)) :
    ∃ y : Fin L → Bool, ∀ d, dec d ≠ some y := by
  by_contra h
  push Not at h
  have hcard := card_describable_le L dec
  have hall : (Finset.univ.filter fun y => ∃ d, dec d = some y) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h y
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega

/-- Exercise 2, quantitatively: a description at least `c` bits shorter than `L` has length at
most `L - c`, so for every decoder fewer than `2 ^ (L + 1 - c)` of the `2 ^ L` words of length
`L` have one. For `c = 1` this leaves a single word; it does not say that most words are
incompressible by one bit. -/
theorem week1_few_compress (L c : ℕ) (dec : ShortWord (L + 1 - c) → Option (Fin L → Bool)) :
    (Finset.univ.filter fun y => ∃ d, dec d = some y).card ≤ 2 ^ (L + 1 - c) - 1 :=
  card_describable_le (L + 1 - c) dec

/-! ## Week 2: resources and certificates -/

/-- The instance with numbers `3, 3` and target `6`: blocks `1011110`, `11110`, `11110`. -/
theorem week2_encode : encodeSS [3, 3] 6 =
    [true, false, true, true, true, true, false,
     true, true, true, true, false,
     true, true, true, true, false] := by decide

/-- A declared `TimeM` cost does not define a class: the decider `fun x => pure (subsetSumDec x)`
returns SUBSET-SUM's answer with declared cost exactly `0` on every input, so it decides in declared
polynomial time. -/
theorem week2_declared_zero :
    ∃ f : List Bool → Cslib.Algorithms.Lean.TimeM ℕ Bool,
      (∀ x, (f x).time = 0) ∧ (∀ x, (f x).ret = subsetSumDec x) ∧
        Cslib.TimeMComplexity.DecidesInDeclaredPolyTime f :=
  ⟨fun x => pure (subsetSumDec x), fun _ => rfl, fun _ => rfl, ⟨0, fun x => by simp⟩⟩

/-- The mask `11` selects both positions, and the verifier accepts. -/
theorem week2_mask_11 : SSVerify.ssCheck (encodeSS [3, 3] 6) [true, true] = true :=
  (SSVerify.ssCheck_encode [3, 3] 6 [true, true]).2 rfl

/-- Masks that select one position reach only `3`. -/
theorem week2_mask_10 :
    SSVerify.ssCheck (encodeSS [3, 3] 6) [true, false] = false ∧
      SSVerify.ssCheck (encodeSS [3, 3] 6) [true] = false := by
  constructor <;> (rw [Bool.eq_false_iff, ne_eq, SSVerify.ssCheck_encode]; decide)

/-- One copy of `3` cannot be used twice: every mask is rejected. -/
theorem week2_no_reuse : ∀ w : List Bool, SSVerify.ssCheck (encodeSS [3] 6) w = false := by
  intro w
  rw [Bool.eq_false_iff, ne_eq, SSVerify.ssCheck_encode]
  rcases w with _ | ⟨b, w⟩
  · decide
  · cases b <;> simp [SSVerify.pick]

/-- The worked proof: some mask is accepted exactly when the exact subset-sum table returns the
target. The verifier enters only through `ssCheck_encode` and `exists_pick`, the table only through
`exactSubsetSum_optimal`. -/
theorem week2_mask_iff_exactSubsetSum (as : List ℕ) (t : ℕ) :
    (∃ w, SSVerify.ssCheck (encodeSS as t) w = true) ↔
      (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum as t).ret = t := by
  obtain ⟨⟨l, hl, hsum⟩, hle, hmax⟩ :=
    Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_optimal as t
  constructor
  · rintro ⟨w, hw⟩
    rw [SSVerify.ssCheck_encode] at hw
    exact le_antisymm hle (hw ▸ hmax _ (SSVerify.pick_sublist as w) hw.le)
  · intro h
    obtain ⟨w, -, hw⟩ := SSVerify.exists_pick hl
    exact ⟨w, (SSVerify.ssCheck_encode as t w).2 (by rw [hw, hsum, h])⟩

/-- A word is a yes-instance of SUBSET-SUM exactly when the verifier accepts it with some mask no
longer than the word. -/
theorem week2_subsetSumDec_iff (x : List Bool) :
    subsetSumDec x = true ↔ ∃ w, w.length ≤ x.length ∧ SSVerify.ssCheck x w = true :=
  SSVerify.subsetSumDec_iff x

/-- Exercise 3: an accepted mask certifies a yes-instance. -/
theorem week2_accept_implies_yes (x w : List Bool) (h : SSVerify.ssCheck x w = true) :
    subsetSumDec x = true := by
  rw [SSVerify.subsetSumDec_iff]
  refine ⟨w.take x.length, by simp, ?_⟩
  unfold SSVerify.ssCheck at h ⊢
  split at h
  · rename_i as t hd
    have hx := SSVerify.decodeSS_eq_some.1 hd
    have hlen : as.length ≤ x.length := by
      rw [← hx, encodeSS, List.length_append]
      exact le_add_left (SSVerify.length_le_flatMap as)
    have key : ∀ (as : List ℕ) (w : List Bool) (n : ℕ), as.length ≤ n →
        SSVerify.pick as (w.take n) = SSVerify.pick as w := by
      intro as
      induction as with
      | nil => intro w n _; rfl
      | cons a as ih =>
        intro w n hn
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
        cases w with
        | nil => simp [SSVerify.pick]
        | cons b w =>
          have hw := ih w n (by simp at hn; omega)
          cases b <;> simp [SSVerify.pick, List.take_succ_cons, hw]
    simpa [key as w x.length hlen] using h
  · exact absurd h (by simp)

/-! ## Week 3: reductions and binary SUBSET-SUM -/

/-- A word that does not decode is rejected for every mask. -/
theorem week3_reject_of_decode_none {x : List Bool} (h : SSVerify.decodeSS x = none) :
    subsetSumDec x = false := by
  rw [Bool.eq_false_iff, ne_eq, SSVerify.subsetSumDec_iff]
  rintro ⟨w, -, hw⟩
  simp [SSVerify.ssCheck, h] at hw

/-- Exercise 1: valid yes and no instances, the zero instances, and four malformed words. -/
theorem week3_classify :
    subsetSumDec (encodeSS [3, 3] 6) = true ∧
      subsetSumDec (encodeSS [3] 6) = false ∧
      subsetSumDec (encodeSS [] 0) = true ∧
      subsetSumDec (encodeSS [] 1) = false ∧
      subsetSumDec [] = false ∧
      subsetSumDec [true] = false ∧
      subsetSumDec [true, true, true, true, true, false, false] = false ∧
      subsetSumDec (encodeSS [3] 3 ++ [true]) = false := by
  refine ⟨week2_accept_implies_yes _ _ week2_mask_11, ?_,
    week2_accept_implies_yes _ [] ((SSVerify.ssCheck_encode [] 0 []).2 rfl), ?_,
    week3_reject_of_decode_none (by decide), week3_reject_of_decode_none (by decide),
    week3_reject_of_decode_none (by decide), week3_reject_of_decode_none (by decide)⟩
  · rw [Bool.eq_false_iff, ne_eq, SSVerify.subsetSumDec_iff]
    rintro ⟨w, -, hw⟩
    simp [week2_no_reuse w] at hw
  · rw [Bool.eq_false_iff, ne_eq, SSVerify.subsetSumDec_iff]
    rintro ⟨w, -, hw⟩
    rw [SSVerify.ssCheck_encode] at hw
    simp [SSVerify.pick] at hw

/-- The two halves of the NP-completeness of binary SUBSET-SUM: the reduction from VERTEX-COVER and
NP membership. -/
theorem week3_reduction : PolyManyOneRed vertexCoverDec subsetSumDec ∧ subsetSumDec ∈ NP :=
  ⟨vertexCoverDec_polyManyOneRed_subsetSumDec, subsetSumDec_mem_NP⟩

/-- Exercise 3: the list of numbers is never longer than its instance word. -/
theorem week3_mask_fits (as : List ℕ) (t : ℕ) : as.length ≤ (encodeSS as t).length := by
  rw [encodeSS, List.length_append]
  exact le_add_left (SSVerify.length_le_flatMap as)

/-! ## Week 4: pseudopolynomial tables -/

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- One unit item at capacity `2 ^ k`: the table records `2 ^ k + 2` events. -/
theorem week4_unit_pow (k : ℕ) : (solve [⟨1, 1⟩] (2 ^ k)).time = 2 ^ k + 2 := by
  rw [solve_time]
  simp

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- Exercise 1(a): one zero-weight item at capacity `0` is taken, with `2` events. -/
theorem week4_zero_capacity : (solve [⟨0, 7⟩] 0).ret.value = 7 ∧ (solve [⟨0, 7⟩] 0).time = 2 := by
  decide

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- Exercise 1(b): capacity `8`, optimum `11`, `40` events. -/
theorem week4_capacity_eight :
    (solve [⟨3, 4⟩, ⟨4, 5⟩, ⟨5, 7⟩, ⟨2, 3⟩] 8).ret.value = 11 ∧
      (solve [⟨3, 4⟩, ⟨4, 5⟩, ⟨5, 7⟩, ⟨2, 3⟩] 8).time = 40 := by
  decide

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- `solve_correct` on capstone case A: the returned set is feasible, its value is reported
exactly, and no feasible set is worth more than `6`. -/
theorem week4_solve_correct_caseA :
    Feasible [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4 (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).ret.chosen ∧
      (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).ret.value =
        totalValue [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).ret.chosen ∧
      ∀ chosen, Feasible [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4 chosen →
        totalValue [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] chosen ≤ 6 := by
  obtain ⟨h1, h2, h3⟩ := solve_correct [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4
  have h6 : (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).ret.value = 6 := by decide
  exact ⟨h1, h2, fun c hc => h6 ▸ h3 c hc⟩

/-- The sparse-list table's upper bound on `[3, 3]` with target `6`: at most
`1 + 2 + 15 · 7 = 108` selected events. -/
theorem week4_sparse_upper :
    (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum [3, 3] 6).time ≤ 108 := by
  have := Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_time_le_numeric [3, 3] 6
  simpa using this

/-- The sparse-list table's lower bound on the powers of two, as stated in the library. -/
theorem week4_sparse_lower (n : ℕ) :
    2 ^ n - 1 ≤ (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum
      ((List.range n).map (fun j => 2 ^ j)) (2 ^ n - 1)).time :=
  Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_time_ge_powers_of_two n

/-- The instance word of the numbers `1, 2, 4, 8` with target `15` has `4² + 4 · 4 + 1 = 33`
bits. -/
theorem week4_powers_word_length :
    (encodeSS ((List.range 4).map (fun j => 2 ^ j)) (2 ^ 4 - 1)).length = 4 * 4 + 4 * 4 + 1 := by
  decide

/-! ## Week 5: minimization, maximization and charging -/

open Cslib.Algorithms.Lean.TimeM in
/-- Exercise 1: the scan on a path, on the same path with its middle edge first, on two disjoint
edges, and on the empty list. -/
theorem week5_scans :
    (approxVertexCover [((0 : ℕ), 1), (1, 2), (2, 3)]).ret = {0, 1, 2, 3} ∧
      (approxVertexCover [((1 : ℕ), 2), (0, 1), (2, 3)]).ret = {1, 2} ∧
      (approxVertexCover [((0 : ℕ), 1), (2, 3)]).ret.card = 4 ∧
      (approxVertexCover ([] : List (ℕ × ℕ))).ret = ∅ ∧
      (approxVertexCover [((0 : ℕ), 1), (1, 2), (2, 3)]).time = 3 := by
  refine ⟨by decide, by decide, by decide, rfl, by simp⟩

/-- The edge list of the path `0 - 1 - 2 - 3`. -/
def pathEdges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3)]

/-- The path as a simple graph. -/
def pathGraph4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ pathEdges

instance : DecidableRel pathGraph4.Adj := fun a b => by
  unfold pathGraph4; simp only [SimpleGraph.fromRel_adj]; infer_instance

open Cslib.Algorithms.Lean.TimeM in
/-- The general guarantee instantiated on the path. -/
theorem week5_path_guarantee :
    pathGraph4.IsVertexCover ↑(approxVertexCover pathEdges).ret ∧
      ((approxVertexCover pathEdges).ret.card : ℕ∞) ≤ 2 * pathGraph4.vertexCoverNum :=
  approxVertexCover_two_approximation pathGraph4 pathEdges (by decide) (by decide)

/-- `m` vertex-disjoint pairs `(2i, 2i + 1)` starting at index `k`. -/
def disjointPairs (k m : ℕ) : List (ℕ × ℕ) := (List.range' k m).map fun i => (2 * i, 2 * i + 1)

open Cslib.Algorithms.Lean.TimeM in
/-- Starting from the cover `{0, …, 2k − 1}`, the scan of the pairs `(2i, 2i + 1)` for
`k ≤ i < k + m` takes every pair and returns `{0, …, 2(k + m) − 1}`. -/
theorem scan_disjointPairs (m : ℕ) :
    ∀ k, (vertexCoverScan (Finset.range (2 * k)) (disjointPairs k m)).ret =
      Finset.range (2 * (k + m)) := by
  induction m with
  | zero => intro k; simp [disjointPairs, vertexCoverScan]
  | succ m ih =>
    intro k
    have hcons : disjointPairs k (m + 1) = (2 * k, 2 * k + 1) :: disjointPairs (k + 1) m := by
      simp [disjointPairs, List.range'_succ]
    rw [hcons]
    have hnot : ¬ (2 * k ∈ Finset.range (2 * k) ∨ 2 * k + 1 ∈ Finset.range (2 * k)) := by simp
    have hstep : (vertexCoverScan (Finset.range (2 * k))
        ((2 * k, 2 * k + 1) :: disjointPairs (k + 1) m)).ret =
        (vertexCoverScan (insert (2 * k) (insert (2 * k + 1) (Finset.range (2 * k))))
          (disjointPairs (k + 1) m)).ret := by
      simp [vertexCoverScan]
    rw [hstep]
    have hins : insert (2 * k) (insert (2 * k + 1) (Finset.range (2 * k))) =
        Finset.range (2 * (k + 1)) := by
      ext x; simp; omega
    rw [hins, ih (k + 1)]
    congr 2; omega

open Cslib.Algorithms.Lean.TimeM in
/-- Week 5, exercise 2: on `m` disjoint edges the scan returns `2m` vertices, a cover of `m`
vertices exists, every cover has at least `m`, and the scan's cover has no complement in the
`2m` vertices although `m` of them are pairwise non-adjacent. -/
theorem week5_disjoint_edges (m : ℕ) :
    (approxVertexCover (disjointPairs 0 m)).ret.card = 2 * m ∧
      (∀ e ∈ disjointPairs 0 m, e.1 ∈ (Finset.range m).image (2 * ·) ∨
        e.2 ∈ (Finset.range m).image (2 * ·)) ∧
      ((Finset.range m).image (2 * ·)).card = m ∧
      (∀ S : Finset ℕ, (∀ e ∈ disjointPairs 0 m, e.1 ∈ S ∨ e.2 ∈ S) → m ≤ S.card) ∧
      Finset.range (2 * m) \ (approxVertexCover (disjointPairs 0 m)).ret = ∅ ∧
      (∀ e ∈ disjointPairs 0 m, ¬ (e.1 ∈ (Finset.range m).image (2 * ·) ∧
        e.2 ∈ (Finset.range m).image (2 * ·))) := by
  have hscan : (approxVertexCover (disjointPairs 0 m)).ret = Finset.range (2 * m) := by
    have := scan_disjointPairs m 0
    simpa [approxVertexCover] using this
  have hmem : ∀ e, e ∈ disjointPairs 0 m ↔ ∃ i < m, e = (2 * i, 2 * i + 1) := by
    intro e; simp [disjointPairs, List.mem_map, List.mem_range', eq_comm]
  refine ⟨by simp [hscan], ?_, ?_, ?_, by simp [hscan], ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := (hmem e).1 he
    left; simp only [Finset.mem_image, Finset.mem_range]; exact ⟨i, hi, rfl⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  · intro S hS
    have hcov : ∀ i ∈ Finset.range m, 2 * i ∈ S ∨ 2 * i + 1 ∈ S := fun i hi =>
      hS _ ((hmem _).2 ⟨i, Finset.mem_range.1 hi, rfl⟩)
    classical
    let g : ℕ → ℕ := fun i => if 2 * i ∈ S then 2 * i else 2 * i + 1
    have hg : ∀ i ∈ Finset.range m, g i ∈ S := by
      intro i hi; by_cases h : 2 * i ∈ S
      · simp [g, h]
      · simp only [g, h, ite_false]; exact (hcov i hi).resolve_left h
    have hinj : Set.InjOn g (Finset.range m) := by
      intro a _ b _ hab
      have ha : g a / 2 = a := by by_cases h : 2 * a ∈ S <;> simp [g, h]; omega
      have hb : g b / 2 = b := by by_cases h : 2 * b ∈ S <;> simp [g, h]; omega
      rw [← ha, ← hb, hab]
    simpa using Finset.card_le_card_of_injOn g hg hinj
  · intro e he ⟨_, h2⟩
    obtain ⟨i, _, rfl⟩ := (hmem e).1 he
    simp at h2; omega

/-- Exercise 3: with nonnegative values, every feasible output meets `ALG ≥ α · OPT` when
`OPT = 0`. -/
theorem week5_opt_zero (α alg : ℝ) (h : 0 ≤ alg) : α * 0 ≤ alg := by simpa using h

/-! ## Week 10: the additive rounding step -/

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- `knapsack_scaling_loss` on capstone case A with divisor `2`: some feasible set is optimal for
the rounded profits and within `n · K = 6` of the optimum. -/
theorem week10_additive_instance :
    ∃ S : Finset (Fin 3), (∑ i ∈ S, ![3, 2, 2] i) ≤ 4 ∧
      optVal ![3, 2, 2] ![5, 3, 3] 4 ≤ (∑ i ∈ S, ![5, 3, 3] i) + 3 * 2 := by
  obtain ⟨S, hS, -, h⟩ := knapsack_scaling_loss ![3, 2, 2] ![5, 3, 3] 4 2 (by norm_num)
  exact ⟨S, hS, h⟩

/-! ## Week 11: the uniform random cut of a triangle -/

open Cslib.Algorithms.Lean.MaxCut in
/-- Summed over the eight assignments, a triangle has `12` cut edges: expectation `3/2`. -/
theorem week11_triangle_sum : ∑ x : Fin 3 → Bool, cutCount (⊤ : SimpleGraph (Fin 3)) x = 12 := by
  rw [sum_cutCount]
  decide

open Cslib.Algorithms.Lean.MaxCut in
/-- Exercise 3: for a graph with at least one vertex the average number of cut edges over all
`2 ^ |V|` assignments is `|E| / 2`. -/
theorem week11_average {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 0 < Fintype.card V) :
    ((∑ x : V → Bool, cutCount G x : ℕ) : ℚ) / 2 ^ Fintype.card V = G.edgeFinset.card / 2 := by
  rw [sum_cutCount]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  push_cast
  rw [pow_succ]
  field_simp

/-! ## Week 12: tails -/

open MeasureTheory ProbabilityTheory in
/-- Exercise 1: Hoeffding's inequality for two independent variables in `[0, 1]` at `t = 1/2`
gives at most `2 exp (-1) = 2/e`. -/
theorem week12_hoeffding_two {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Z : Fin 2 → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun Z μ) (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (1 / 2 : ℝ) ≤ |(1 / ((2 : ℕ) : ℝ)) * ∑ i, Z i ω -
        (1 / ((2 : ℕ) : ℝ)) * ∑ i, μ[Z i]|} ≤ 2 * Real.exp (-1) := by
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le h_indep hmeas hZ
    (t := 1 / 2) (by norm_num)
  calc _ ≤ _ := h
    _ = 2 * Real.exp (-1) := by norm_num

/-- `2 exp (-1) < 1`: the Hoeffding bound for two variables at `t = 1/2` is below `1`. -/
theorem week12_bound_below_one : 2 * Real.exp (-1) < 1 := by
  have h : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [mul_inv_lt_iff₀ hpos]; linarith

/-- The probabilistic method on a finite law: if `p` is a nonnegative weight on a finite type with
total `1`, some outcome of positive weight has value at least the mean `∑ p y * f y`. -/
theorem week12_exists_pos_mean_le {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) : ∃ x, 0 < p x ∧ ∑ y, p y * f y ≤ f x := by
  by_contra h
  push Not at h
  obtain ⟨x0, hx0⟩ : ∃ x, 0 < p x := by
    by_contra h'
    push Not at h'
    have : ∑ x, p x ≤ 0 := Finset.sum_nonpos fun x _ => h' x
    linarith
  have hlt : ∑ y, p y * f y < ∑ y, p y * ∑ z, p z * f z := by
    apply Finset.sum_lt_sum
    · intro y _
      rcases (hp y).lt_or_eq with hy | hy
      · exact mul_le_mul_of_nonneg_left (h y hy).le (hp y)
      · rw [← hy, zero_mul, zero_mul]
    · exact ⟨x0, Finset.mem_univ _, mul_lt_mul_of_pos_left (h x0 hx0) hx0⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- Exercise 2, as a law: with probability `1/100` the value `0` and with probability `99/100` the
value `100`, the mean is `99`, the outcome `0` has positive probability, and by the probabilistic
method some outcome of positive probability is at least `99`. -/
theorem week12_rare_atom_law :
    ∑ y, (![1 / 100, 99 / 100] : Fin 2 → ℝ) y * (![0, 100] : Fin 2 → ℝ) y = 99 ∧
      0 < (![1 / 100, 99 / 100] : Fin 2 → ℝ) 0 ∧ (![0, 100] : Fin 2 → ℝ) 0 = 0 ∧
      ∃ x, 0 < (![1 / 100, 99 / 100] : Fin 2 → ℝ) x ∧ 99 ≤ (![0, 100] : Fin 2 → ℝ) x := by
  have hmean : ∑ y, (![1 / 100, 99 / 100] : Fin 2 → ℝ) y * (![0, 100] : Fin 2 → ℝ) y = 99 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨hmean, by norm_num, rfl, ?_⟩
  obtain ⟨x, hx, hle⟩ := week12_exists_pos_mean_le (![1 / 100, 99 / 100] : Fin 2 → ℝ)
    (![0, 100] : Fin 2 → ℝ) (fun x => by fin_cases x <;> norm_num) (by norm_num [Fin.sum_univ_two])
  exact ⟨x, hx, hmean ▸ hle⟩

/-- Exercise 2: uniform on 100 outcomes, a variable that is `0` on one outcome and `100` on the
others has mean `99` and minimum `0`. -/
theorem week12_rare_atom :
    (∑ i : Fin 100, (if i = 0 then 0 else 100 : ℕ)) = 99 * 100 ∧
      (if (0 : Fin 100) = 0 then 0 else 100 : ℕ) = 0 := by
  decide +kernel

/-! ## Week 13: the triangle's maximum cut and its certificate -/

open Cslib.Algorithms.Lean.MaxCut in
/-- The assignment `010` cuts two edges, no assignment cuts three, and the constant assignments
cut none. -/
theorem week13_triangle :
    cutCount (⊤ : SimpleGraph (Fin 3)) ![false, true, false] = 2 ∧
      (∀ x : Fin 3 → Bool, cutCount (⊤ : SimpleGraph (Fin 3)) x ≤ 2) ∧
      cutCount (⊤ : SimpleGraph (Fin 3)) (fun _ => false) = 0 := by
  decide

/-! ## Week 14: randomized rounding for MAX SAT -/

open CSLibExt.Algorithms.Approximation.MaxSat

/-- Exercise 1: two distinct literals under fair rounding. -/
theorem week14_two_literals :
    clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true), (1, true)] (by decide) = 3 / 4 := by
  rw [clauseSatProb_half _ (by decide)]
  norm_num

/-- Exercise 1: `β₁ = 1`, `β₂ = 3/4`, `β₃ = 19/27`. -/
theorem week14_beta :
    roundingFactor 1 = 1 ∧ roundingFactor 2 = 3 / 4 ∧ roundingFactor 3 = 19 / 27 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [roundingFactor]

/-- Exercise 3: `α_k + β_k = 3/2` for `k = 1, 2`. -/
theorem week14_sum_one_two :
    (1 - (1 / 2 : ℝ) ^ 1) + roundingFactor 1 = 3 / 2 ∧
      (1 - (1 / 2 : ℝ) ^ 2) + roundingFactor 2 = 3 / 2 := by
  refine ⟨?_, ?_⟩ <;> norm_num [roundingFactor]

/-- The single clause `x₀ ∨ x₁ ∨ x₂`. -/
def week14Clause : Fin 1 → Cslib.Logic.LegacyPL.CNFClause :=
  fun _ => [(0, true), (1, true), (2, true)]

/-- The relaxation point `y = 1/3` for every variable (with `z = 1`). -/
noncomputable def week14Y : ℕ → ℝ := fun _ => 1 / 3

theorem week14Y_mem : ∀ i, 0 ≤ week14Y i ∧ week14Y i ≤ 1 := fun _ => by norm_num [week14Y]

/-- Exercise 2(a): `y = 1/3`, `z = 1` is an optimal LP point for `x₀ ∨ x₁ ∨ x₂`, and rounding with
it satisfies the clause with probability `19/27 < 3/4`, while the fair assignment gives `7/8`. -/
theorem week14_lp_only_below :
    LPFeasible week14Clause week14Y (fun _ => 1) ∧
      (∀ y' z', LPFeasible week14Clause y' z' →
        ∑ j, (1 : ℝ) * z' j ≤ ∑ j : Fin 1, (1 : ℝ) * (fun _ => (1 : ℝ)) j) ∧
      clauseSatProb week14Y week14Y_mem [(0, true), (1, true), (2, true)] (by decide) = 19 / 27 ∧
      (19 / 27 : ℝ) < 3 / 4 ∧
      clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true), (1, true), (2, true)] (by decide) =
        7 / 8 := by
  refine ⟨⟨week14Y_mem, fun _ => ⟨by norm_num, le_rfl, ?_⟩⟩, ?_, ?_, by norm_num, ?_⟩
  · norm_num [lpClauseBound, literalProb, week14Clause, week14Y]
  · rintro y' z' ⟨-, hz⟩
    simpa using (hz 0).2.1
  · norm_num [clauseSatProb, literalProb, week14Y]
  · rw [clauseSatProb_half _ (by decide)]
    norm_num

/-- The point `y = 1/3`, `z = 1` is feasible for the relaxation of the single clause
`x₀ ∨ x₁ ∨ x₂`. -/
theorem week14_feasible : LPFeasible week14Clause week14Y (fun _ => 1) :=
  ⟨week14Y_mem, fun _ => ⟨by norm_num, le_rfl,
    by norm_num [lpClauseBound, literalProb, week14Clause, week14Y]⟩⟩

theorem week14_nodup : ∀ j, ((week14Clause j).map Prod.fst).Nodup := fun _ => by
  unfold week14Clause; decide

/-- The point `y = 1/3`, `z = 1` is optimal for the relaxation of the single clause
`x₀ ∨ x₁ ∨ x₂` with unit weight: every feasible point has objective at most `1`. -/
theorem week14_optimal : ∀ (y' : ℕ → ℝ) (z' : Fin 1 → ℝ), LPFeasible week14Clause y' z' →
    ∑ j : Fin 1, (fun _ => (1 : ℝ)) j * z' j ≤
      ∑ j : Fin 1, (fun _ => (1 : ℝ)) j * (fun _ => (1 : ℝ)) j := by
  rintro y' z' ⟨-, hz⟩
  simpa using (hz 0).2.1

/-- Exercise 2(b): one rounding sample leaves `x₀ ∨ x₁ ∨ x₂` unsatisfied with probability
`8/27`; `clauseSatProb_eq_sum_assignments` proves the closed form is the probability. -/
theorem week14_single_sample :
    1 - clauseSatProb week14Y week14Y_mem [(0, true), (1, true), (2, true)] (by decide) =
      8 / 27 := by
  norm_num [clauseSatProb, literalProb, week14Y]

/-- For the single clause `x₀ ∨ x₁ ∨ x₂` with unit weight and its relaxation optimum `y = 1/3`,
`z = 1`, for every assignment `3/4` of its satisfied weight is at most the better of the expected
weights under fair and under `y`-rounding. -/
theorem week14_optimal_rounding (a : ℕ → Bool) :
    (3 / 4 : ℝ) * satisfiedWeight (fun _ => 1) week14Clause a ≤
      max (expectedWeight (fun _ => 1) week14Clause week14_nodup (fun _ => 1 / 2) half_mem_Icc)
        (expectedWeight (fun _ => 1) week14Clause week14_nodup week14Y week14_feasible.1) :=
  three_quarters_le_max_expectedWeight_of_optimal week14_nodup (fun _ => by norm_num)
    week14_feasible week14_optimal a

/-! ## Week 15: capstone cases and the conditional consequence -/

open Cslib.Algorithms.Lean.TimeM.Knapsack in
/-- Capstone case A: on items `(3, 5), (2, 3), (2, 3)` at capacity `4` the capacity table finds
`6` with `3 · 5 + 3 = 18` events. -/
theorem week15_caseA_table :
    (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).ret.value = 6 ∧
      (solve [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4).time = 18 := by
  decide

/-- The input word of capstone case B, for this capstone only: the framed number of vertices,
then one adjacency bit per pair `(i, j)` with `i < j` in lexicographic order; unit weights are
implicit. -/
def caseBWord : List Bool :=
  MetaMathlibExt.BitstringEncoding.delimit (Computability.encodeNat 3) ++
    [decide ((⊤ : SimpleGraph (Fin 3)).Adj 0 1), decide ((⊤ : SimpleGraph (Fin 3)).Adj 0 2),
      decide ((⊤ : SimpleGraph (Fin 3)).Adj 1 2)]

/-- Capstone case B: the triangle's word is `11110 111`, eight bits. -/
theorem week15_caseB_word :
    caseBWord = [true, true, true, true, false, true, true, true] ∧ caseBWord.length = 8 := by
  decide

/-- Canonical P is contained in canonical NP, with the empty certificate. -/
theorem week15_p_subset_np : P ⊆ NP := P_subset_NP

/-- If binary SUBSET-SUM were in canonical P, every canonical NP language would be. -/
theorem np_subset_p_of_subsetSumDec_mem_p (h : subsetSumDec ∈ P) : NP ⊆ P :=
  NPHard.NP_subset_P subsetSumDec_npComplete.2 h

/-- If binary SUBSET-SUM were in canonical P, then `P = NP`; this is an implication, not a proof
of `P = NP`. -/
theorem p_eq_np_of_subsetSumDec_mem_p (h : subsetSumDec ∈ P) : P = NP :=
  NPComplete.P_eq_NP subsetSumDec_npComplete h

end AtlasTeaching.AlgorithmsForEconCS
