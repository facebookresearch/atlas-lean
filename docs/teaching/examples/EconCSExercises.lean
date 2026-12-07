/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Computability.Complexity.Karp.SubsetSumDynamicProgramming
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Algorithms.Lean.DynamicProgramming.ExactSubsetSum
import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackBinarySize
import CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking
import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf
import CSLibExt.Algorithms.Lean.Approximation.KnapsackFPTAS
import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalProbability
import CSLibExt.Algorithms.Lean.Approximation.MaxSatRounding
import CSLibExt.Algorithms.Lean.Approximation.VertexCover
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-! # Exercises across the Algorithms for EconCS units

These worked proofs combine the library APIs. For example, count explicit output bits rather
than merely decoding a compressed description; compare two greedy rankings on the same bids;
and lift an exact one-run probability to independent repetitions. The binary-size formulas
use the actual codecs. The dense-table bound counts its declared cell and reconstruction
events; it is not a Turing-machine running time.
-/

set_option autoImplicit false

namespace AtlasTeaching.EconCS.Exercises

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Algorithms.Lean.TimeM.Knapsack Cslib.Complexity.Karp

/-! ## Encodings and witnesses -/

/-- A bit followed by the self-delimited binary count of its repetitions. -/
def describeRun (b : Bool) (n : ℕ) : List Bool := b :: delimit (Computability.encodeNat n)

/-- A `2^k`-bit output can be named by exactly `2k+4` input bits in this format. -/
theorem run_lengths (b : Bool) (k : ℕ) :
    (describeRun b (2 ^ k)).length = 2 * k + 4 ∧
    (List.replicate (2 ^ k) b).length = 2 ^ k := by
  simp [describeRun, length_delimit, BinaryNatEncoding.length_encodeNat, Nat.size_pow]
  omega

/-- No polynomial growth bound in the size of the description bounds the explicit output length,
even when the bit is fixed. In a model that emits at most one bit per step this length is an
output-time lower bound, not a lower bound for algorithms returning compressed output. -/
theorem explicit_run_not_poly_in_description (b : Bool) :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ k : ℕ,
      (List.replicate (2 ^ k) b).length ≤ f (describeRun b (2 ^ k)).length := by
  rintro ⟨f, hf, h⟩
  obtain ⟨c, d, hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((c * 7 ^ d : ℕ) : ℝ)
  have hzero : Filter.Tendsto (fun k : ℕ => ((c * 7 ^ d : ℕ) : ℝ) * ((k : ℝ) ^ d / 2 ^ k))
      Filter.atTop (nhds 0) := by simpa using hlim
  obtain ⟨k, hk, hsmall⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (hzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hsmall
  have hlt : c * 7 ^ d * k ^ d < 2 ^ k := by exact_mod_cast hsmall
  have hu := (h k).trans (hbound _)
  rw [(run_lengths b k).1, List.length_replicate] at hu
  have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show 2 * k + 4 + 1 ≤ 7 * k by omega) d)
  rw [mul_pow, ← Nat.mul_assoc] at hmul
  omega

private theorem size_pow_sub_one (n : ℕ) : (2 ^ n - 1).size = n := by
  apply le_antisymm
  · apply Nat.size_le.mpr
    have : 0 < 2 ^ n := by positivity
    omega
  · cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      apply Nat.lt_size.mpr
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega

private theorem list_frames (n : ℕ) :
    (((List.range n).map (fun j => 2 ^ j : ℕ → ℕ)).flatMap
      (fun a => delimit (Computability.encodeNat a))).length = n ^ 2 + 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      length_delimit, BinaryNatEncoding.length_encodeNat, Nat.size_pow]
    ring

/-- The exact bit length of the powers-of-two lower-bound family for the sparse subset-sum DP.
The target's frame is counted as well as the frames of the `n` items. -/
theorem length_encodeSS_powers (n : ℕ) :
    (encodeSS ((List.range n).map (fun j => 2 ^ j)) (2 ^ n - 1)).length = n ^ 2 + 4 * n + 1 := by
  rw [encodeSS, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    size_pow_sub_one, list_frames]
  omega

open Cslib.Algorithms.Lean.ExactSubsetSum in
/-- On the powers-of-two family, no polynomially bounded function of the actual binary instance
length bounds the sparse solver's counted events. This is a statement about `exactSubsetSum`,
not about the complexity of the SUBSET-SUM language. -/
theorem sparse_time_not_poly_in_word :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n : ℕ,
      let xs := (List.range n).map (fun j => 2 ^ j)
      let t := 2 ^ n - 1
      (exactSubsetSum xs t).time ≤ f (encodeSS xs t).length := by
  rintro ⟨f, hf, h⟩
  obtain ⟨c, d, hb⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  apply explicit_run_not_poly_in_description false
  refine ⟨fun L => (c + 1) * (L + 1) ^ (2 * d), ?_, ?_⟩
  · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c + 1, 2 * d, fun _ => le_rfl⟩
  · intro n
    rw [(run_lengths false n).1, List.length_replicate]
    have hlo := (exactSubsetSum_time_ge_powers_of_two n).trans ((h n).trans (hb _))
    rw [length_encodeSS_powers] at hlo
    have hsize : n ^ 2 + 4 * n + 1 + 1 ≤ (2 * n + 4 + 1) ^ 2 := by nlinarith
    have hpow := Nat.pow_le_pow_left hsize d
    rw [← pow_mul] at hpow
    have hu := Nat.mul_le_mul_left c hpow
    have hpos : 0 < (2 * n + 4 + 1) ^ (2 * d) := pow_pos (by omega) _
    change 2 ^ n ≤ (c + 1) * (2 * n + 4 + 1) ^ (2 * d)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- If `W ≤ n^c`, the dense solver's counted cost is at most `L(L^c+2)` on its actual binary
input of length `L`. This bounds the cost of this named algorithm under its cell/row model. -/
theorem solve_ticks_of_bounded_capacity (items : List Item) (W c : ℕ) (hw : W ≤ items.length ^ c) :
    let L := (encodeInstance items W).length
    (solve items W).time ≤ L * (L ^ c + 2) := by
  intro L
  let raw := items.map fun i => (i.weight, i.value)
  have hd : bitDecode (encodeInstance items W) = some (W, raw) := decode_encodeInstance items W
  have hn : items.length ≤ L := by
    simpa [raw, L] using Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hd
  have hwl := hw.trans (Nat.pow_le_pow_left hn c)
  rw [solve_time, ← Nat.mul_succ]
  exact Nat.mul_le_mul hn (Nat.add_le_add_right hwl 2)

example : (describeRun true 3).length = 6 ∧ (describeRun true 16).length = 12 := by decide
example : (encodeSS [] 0).length = 1 := by decide +kernel

/-- The recognizer accepts exactly the words with a mask no longer than the input. -/
theorem week3_dp_iff_mask (x : List Bool) :
    subsetSumDP x = true ↔ ∃ w, w.length ≤ x.length ∧ SSVerify.ssCheck x w = true := by
  rw [subsetSumDP_eq_subsetSumDec]
  exact SSVerify.subsetSumDec_iff x

/-- On instance words the recognizer accepts exactly when the exact table hits the target. -/
theorem week2_dp_iff_exactSubsetSum (as : List ℕ) (t : ℕ) :
    subsetSumDP (encodeSS as t) = true ↔
      (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum as t).ret = t := by
  rw [subsetSumDP_encodeSS]
  obtain ⟨⟨l, hl, hsum⟩, hle, hmax⟩ :=
    Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_optimal as t
  constructor
  · rintro ⟨l', hl', hsum'⟩
    exact le_antisymm hle (hsum' ▸ hmax l' hl' hsum'.le)
  · intro h
    exact ⟨l, hl, hsum.trans h⟩

private def wireDigits (s : String) : List Bool := s.toList.map (· == '1')

/-- Decode the actual ten-bit run description: after its leading bit the count occupies one
complete frame. Expanding that count gives eight ones. -/
theorem run_word_eight :
    (do
      let bit :: tail := wireDigits "1101010110" | none
      let (payload, []) ← undelimit tail | none
      pure (List.replicate (Computability.decodeNat payload) bit)) =
      some (wireDigits "11111111") := by decide +kernel

/-- The two equal numbers occupy distinct positions in the 17-bit instance. The masks `10` and
`1` each select just one copy; `11` selects both. -/
theorem two_threes_wire_masks :
    let word := wireDigits "10111101111011110"
    encodeSS [3, 3] 6 = word ∧ word.length = 17 ∧
      ["11", "10", "1"].map (fun w => SSVerify.ssCheck word (wireDigits w)) =
        [true, false, false] := by decide +kernel

/-- The eight Week 3 instance words in order, including a noncanonical numeral and a dangling
marker after a valid instance. A one-bit zero target is not the empty input. -/
theorem classify_subset_sum_words :
    [encodeSS [3, 3] 6, encodeSS [3] 6, wireDigits "0", encodeSS [] 1, [], wireDigits "1",
      wireDigits "1111100", encodeSS [3] 3 ++ [true]].map subsetSumDP =
      [true, false, true, false, false, false, false, false] := by
  have canonical (xs : List ℕ) (t : ℕ) :
      subsetSumDP (encodeSS xs t) = decide (t ∈ xs.sublists.map List.sum) := by
    apply Bool.eq_iff_iff.mpr
    simp only [subsetSumDP_encodeSS, decide_eq_true_eq, List.mem_map, List.mem_sublists]
  rw [show wireDigits "0" = encodeSS [] 0 by decide +kernel]
  simp only [List.map_cons, List.map_nil, canonical]
  decide +kernel

/-- On a well-formed instance, the sparse solver hits the target exactly when some mask is
accepted, without assuming a length bound on the mask supplied to the verifier. -/
theorem mask_iff_sparse_hits (xs : List ℕ) (t : ℕ) :
    (∃ w, SSVerify.ssCheck (encodeSS xs t) w = true) ↔
      (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum xs t).ret = t := by
  rw [← week2_dp_iff_exactSubsetSum, subsetSumDP_encodeSS]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, SSVerify.pick_sublist xs w, (SSVerify.ssCheck_encode xs t w).mp hw⟩
  · rintro ⟨l, hl, ht⟩
    obtain ⟨w, _, hw⟩ := SSVerify.exists_pick hl
    exact ⟨w, (SSVerify.ssCheck_encode xs t w).mpr (hw ▸ ht)⟩

/-! ## Week 5: the edge-scan vertex cover -/

section Week5

open Cslib.Algorithms.Lean.TimeM (approxVertexCover approxVertexCover_matching
  approxVertexCover_time)

/-- On a finite vertex type, a cover with `k` vertices together with a lower bound `k` on every
cover given as a finite set determines the vertex cover number. -/
theorem vertexCoverNum_eq_of_finset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Finset V) (hc : ∀ ⦃v w⦄, G.Adj v w → v ∈ c ∨ w ∈ c)
    (hmin : ∀ s : Finset V, (∀ ⦃v w⦄, G.Adj v w → v ∈ s ∨ w ∈ s) → c.card ≤ s.card) :
    G.vertexCoverNum = c.card := by
  apply le_antisymm
  · have h : G.IsVertexCover (c : Set V) := fun v w h => by simpa using hc h
    simpa [Set.encard_coe_eq_coe_finsetCard] using h.vertexCoverNum_le
  · obtain ⟨s, hs, hcov⟩ := G.vertexCoverNum_exists
    rw [← hs, ← (Set.toFinite s).coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hmin (Set.toFinite s).toFinset fun v w h => by simpa using hcov h

/-- The path `0 - 1 - 2 - 3` listed with its middle edge first. -/
def week5PathMiddleFirst : List (Fin 4 × Fin 4) := [(1, 2), (0, 1), (2, 3)]

/-- The same path listed in order. -/
def week5PathInOrder : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3)]

/-- The path on four vertices as a simple graph. -/
def week5PathGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ week5PathMiddleFirst

instance : DecidableRel week5PathGraph.Adj := fun a b => by
  unfold week5PathGraph SimpleGraph.fromRel; infer_instance

/-- **Week 5, exercise 1: the path.** Both listings present the path graph (every listed pair is
an edge and every edge is listed). Listed in order, the scan takes `(0, 1)` and `(2, 3)` and
returns all four vertices; listed with the middle edge first it takes `(1, 2)` and returns
`{1, 2}`. Each run costs `3`, one unit per listed pair. The vertex cover number of the path is
`2`, so the first output attains the factor `2` and the second is optimal. -/
theorem week5_path_both_orders :
    (∀ e ∈ week5PathInOrder, week5PathGraph.Adj e.1 e.2) ∧
      (∀ ⦃u v⦄, week5PathGraph.Adj u v →
        (u, v) ∈ week5PathInOrder ∨ (v, u) ∈ week5PathInOrder) ∧
      (∀ e ∈ week5PathMiddleFirst, week5PathGraph.Adj e.1 e.2) ∧
      (∀ ⦃u v⦄, week5PathGraph.Adj u v →
        (u, v) ∈ week5PathMiddleFirst ∨ (v, u) ∈ week5PathMiddleFirst) ∧
      (approxVertexCover week5PathInOrder).ret = Finset.univ ∧
      (approxVertexCover week5PathMiddleFirst).ret = {1, 2} ∧
      (approxVertexCover week5PathInOrder).time = 3 ∧
      (approxVertexCover week5PathMiddleFirst).time = 3 ∧
      week5PathGraph.vertexCoverNum = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    approxVertexCover_time _, approxVertexCover_time _, ?_⟩
  have h := vertexCoverNum_eq_of_finset week5PathGraph {1, 2} (by decide) (by decide)
  rw [h]
  rfl

/-- **Week 5, exercise 1: the triangle.** The scan of `(0, 1), (1, 2), (2, 0)` takes the first
pair and returns `{0, 1}` at cost `3`; the triangle's vertex cover number is `2`. -/
theorem week5_triangle :
    (∀ e ∈ ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)),
        (⊤ : SimpleGraph (Fin 3)).Adj e.1 e.2) ∧
      (∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        (u, v) ∈ ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ∨
          (v, u) ∈ ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) ∧
      (approxVertexCover ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))).ret = {0, 1} ∧
      (approxVertexCover ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))).time = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
  refine ⟨by decide, by decide, by decide, approxVertexCover_time _, ?_⟩
  have h := vertexCoverNum_eq_of_finset (⊤ : SimpleGraph (Fin 3)) {0, 1} (by decide) (by decide)
  rw [h]
  rfl

/-- **Week 5, exercise 1: the empty list.** The empty list presents the edgeless graph; the scan
returns the empty cover at cost `0`, and the vertex cover number is `0`, so `0 ≤ 2 · 0`. -/
theorem week5_empty :
    (∀ ⦃u v : Fin 2⦄, (⊥ : SimpleGraph (Fin 2)).Adj u v →
        (u, v) ∈ ([] : List (Fin 2 × Fin 2)) ∨ (v, u) ∈ ([] : List (Fin 2 × Fin 2))) ∧
      (approxVertexCover ([] : List (Fin 2 × Fin 2))).ret = ∅ ∧
      (approxVertexCover ([] : List (Fin 2 × Fin 2))).time = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).vertexCoverNum = 0 := by
  refine ⟨by decide, rfl, rfl, SimpleGraph.vertexCoverNum_bot⟩

/-- The even endpoint `2i` of the `i`-th of `m` disjoint edges, as a vertex of `Fin (2 * m)`. -/
def week5Even {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The odd endpoint `2i + 1` of the `i`-th of `m` disjoint edges. -/
def week5Odd {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The `m` vertex-disjoint pairs `(2i, 2i + 1)` for `i < m`, in increasing order, on the vertex
set `Fin (2 * m)` of exactly their `2m` endpoints. -/
def week5Pairs (m : ℕ) : List (Fin (2 * m) × Fin (2 * m)) :=
  (List.finRange m).map fun i => (week5Even i, week5Odd i)

/-- The graph of `m` disjoint edges on exactly their `2m` endpoints. -/
def week5PairsGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ week5Pairs m

theorem mem_week5Pairs {m : ℕ} {e : Fin (2 * m) × Fin (2 * m)} :
    e ∈ week5Pairs m ↔ ∃ i : Fin m, e = (week5Even i, week5Odd i) := by
  simp [week5Pairs, eq_comm]

theorem week5PairsGraph_adj {m : ℕ} {a b : Fin (2 * m)} :
    (week5PairsGraph m).Adj a b ↔ ∃ i : Fin m, (a = week5Even i ∧ b = week5Odd i) ∨
      (b = week5Even i ∧ a = week5Odd i) := by
  simp only [week5PairsGraph, SimpleGraph.fromRel_adj, mem_week5Pairs, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · refine ⟨fun hab => ?_, Or.inl ⟨i, h⟩⟩
      have := congrArg Fin.val (h.1.symm.trans (hab.trans h.2))
      simp [week5Even, week5Odd] at this
    · refine ⟨fun hab => ?_, Or.inr ⟨i, h⟩⟩
      have := congrArg Fin.val (h.2.symm.trans (hab.trans h.1))
      simp [week5Even, week5Odd] at this

/-- **Week 5, exercise 2: `m` disjoint edges in any order.** Let `l` list the `m` disjoint edges
in any order (any permutation of `week5Pairs m`). The vertices are exactly their `2m` endpoints,
`Fin (2 * m)`. Then `l` presents the graph of the `m` edges; the scan returns every vertex, `2m`
of them, so the complement of its cover in the whole graph is empty; the vertex cover number is
`m`; and the `m` even endpoints form an independent set. The additive gap `2m − m = m` grows
without bound. -/
theorem week5_disjoint_pairs_any_order (m : ℕ) (l : List (Fin (2 * m) × Fin (2 * m)))
    (hl : l.Perm (week5Pairs m)) :
    (∀ e ∈ l, (week5PairsGraph m).Adj e.1 e.2) ∧
      (∀ ⦃u v⦄, (week5PairsGraph m).Adj u v → (u, v) ∈ l ∨ (v, u) ∈ l) ∧
      (approxVertexCover l).ret = Finset.univ ∧
      (approxVertexCover l).ret.card = 2 * m ∧
      ((approxVertexCover l).ret : Set (Fin (2 * m)))ᶜ = ∅ ∧
      (week5PairsGraph m).vertexCoverNum = m ∧
      (week5PairsGraph m).IsIndepSet
        ((Finset.univ.image (week5Even (m := m)) : Finset (Fin (2 * m))) : Set (Fin (2 * m))) ∧
      (Finset.univ.image (week5Even (m := m))).card = m := by
  have hev : ∀ i : Fin m, (week5Even i).val = 2 * i.val := fun _ => rfl
  have hod : ∀ i : Fin m, (week5Odd i).val = 2 * i.val + 1 := fun _ => rfl
  have hmem : ∀ e, e ∈ l ↔ ∃ i : Fin m, e = (week5Even i, week5Odd i) := fun e =>
    hl.mem_iff.trans mem_week5Pairs
  have hsound : ∀ e ∈ l, (week5PairsGraph m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨i, rfl⟩ := (hmem e).1 he
    exact week5PairsGraph_adj.2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hcomplete : ∀ ⦃u v⦄, (week5PairsGraph m).Adj u v → (u, v) ∈ l ∨ (v, u) ∈ l := by
    intro u v h
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := week5PairsGraph_adj.1 h
    · exact Or.inl ((hmem _).2 ⟨i, rfl⟩)
    · exact Or.inr ((hmem _).2 ⟨i, rfl⟩)
  obtain ⟨A, hA, -, hmeet, hcov, -⟩ := approxVertexCover_matching (week5PairsGraph m) l hsound
  have hall : ∀ e ∈ l, e ∈ A := by
    intro e he
    obtain ⟨f, hf, hef⟩ := hmeet e he
    obtain ⟨i, rfl⟩ := (hmem e).1 he
    obtain ⟨j, rfl⟩ := (hmem f).1 (hA.subset hf)
    have hij : i = j := by
      apply Fin.ext
      simp only [Fin.ext_iff, hev, hod] at hef
      omega
    subst hij
    exact hf
  have hret : (approxVertexCover l).ret = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    rw [hcov]
    have hi : x.val / 2 < m := by have := x.isLt; omega
    refine ⟨(week5Even ⟨x.val / 2, hi⟩, week5Odd ⟨x.val / 2, hi⟩),
      hall _ ((hmem _).2 ⟨_, rfl⟩), ?_⟩
    simp only [Fin.ext_iff, hev, hod]
    omega
  have hinj : Function.Injective (week5Even (m := m)) := fun a b h => by
    apply Fin.ext
    have := congrArg Fin.val h
    rw [hev, hev] at this
    omega
  have hcardE : (Finset.univ.image (week5Even (m := m))).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hc : ∀ ⦃v w⦄, (week5PairsGraph m).Adj v w →
      v ∈ Finset.univ.image (week5Even (m := m)) ∨ w ∈ Finset.univ.image (week5Even (m := m)) := by
    intro v w h
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := week5PairsGraph_adj.1 h
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmin : ∀ s : Finset (Fin (2 * m)), (∀ ⦃v w⦄, (week5PairsGraph m).Adj v w → v ∈ s ∨ w ∈ s) →
      (Finset.univ.image (week5Even (m := m))).card ≤ s.card := by
    intro s hs
    rw [hcardE]
    classical
    let g : Fin m → Fin (2 * m) := fun i => if week5Even i ∈ s then week5Even i else week5Odd i
    have hg : ∀ i ∈ (Finset.univ : Finset (Fin m)), g i ∈ s := by
      intro i _
      by_cases h : week5Even i ∈ s
      · simp only [g, h, ite_true]
      · simp only [g, h, ite_false]
        exact (hs (week5PairsGraph_adj.2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩)).resolve_left h
    have hv : ∀ i, (g i).val / 2 = i.val := by
      intro i
      by_cases h : week5Even i ∈ s <;> simp only [g, h, ite_true, ite_false, hev, hod] <;> omega
    have hginj : Set.InjOn g (Finset.univ : Finset (Fin m)) := by
      intro a _ b _ hab
      apply Fin.ext
      rw [← hv a, ← hv b, hab]
    simpa using Finset.card_le_card_of_injOn g hg hginj
  refine ⟨hsound, hcomplete, hret, by simp [hret], by simp [hret], ?_, ?_, hcardE⟩
  · rw [vertexCoverNum_eq_of_finset (week5PairsGraph m) _ hc hmin, hcardE]
  · intro a ha b hb hab hadj
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, h | h⟩ := week5PairsGraph_adj.1 hadj <;>
      simp only [Fin.ext_iff, hev, hod] at h <;> omega

/-- `m = 0`: there are no vertices, and the scan's empty cover is all of them. -/
example : week5Pairs 0 = [] ∧ (approxVertexCover (week5Pairs 0)).ret = Finset.univ ∧
    (week5PairsGraph 0).vertexCoverNum = 0 := by
  obtain ⟨-, -, h1, -, -, h2, -⟩ := week5_disjoint_pairs_any_order 0 _ (List.Perm.refl _)
  exact ⟨rfl, h1, by exact_mod_cast h2⟩

/-- `m = 1`: one edge on the two vertices of `Fin 2`; the scan returns both, the complement of
the cover is empty, and the vertex cover number is `1`. -/
example : week5Pairs 1 = [(0, 1)] ∧ (approxVertexCover (week5Pairs 1)).ret = {0, 1} ∧
    ((approxVertexCover (week5Pairs 1)).ret : Set (Fin (2 * 1)))ᶜ = ∅ ∧
    (week5PairsGraph 1).vertexCoverNum = 1 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := week5_disjoint_pairs_any_order 1 _ (List.Perm.refl _)
  exact ⟨by decide, by decide, h1, by simpa using h2⟩

/-- `m = 2` listed in reverse order: the scan still returns all four vertices. -/
example : (approxVertexCover ([(2, 3), (0, 1)] : List (Fin (2 * 2) × Fin (2 * 2)))).ret =
    Finset.univ :=
  (week5_disjoint_pairs_any_order 2 _ (by decide)).2.2.1

/-- Control: if the vertex type is all of `ℕ`, the graph of the one edge `(0, 1)` also has the
isolated vertex `2`, which the scan does not select, so there the complement of the cover is not
empty. The finite vertex set `Fin (2 * m)` above is what makes the complement empty. -/
example : (2 : ℕ) ∉ (approxVertexCover [((0 : ℕ), (1 : ℕ))]).ret ∧
    (∀ v : ℕ, ¬ (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ [((0 : ℕ), (1 : ℕ))]).Adj 2 v) ∧
    ((approxVertexCover [((0 : ℕ), (1 : ℕ))]).ret : Set ℕ)ᶜ ≠ ∅ := by
  have h2 : (2 : ℕ) ∉ (approxVertexCover [((0 : ℕ), (1 : ℕ))]).ret := by decide
  refine ⟨h2, fun v => by simp [SimpleGraph.fromRel_adj], fun h => ?_⟩
  have : (2 : ℕ) ∈ ((approxVertexCover [((0 : ℕ), (1 : ℕ))]).ret : Set ℕ)ᶜ := h2
  rw [h] at this
  exact this

end Week5

/-! ## Week 6: greedy set packing -/

open Cslib.Algorithms.Lean.Approximation.GreedySetPacking

/-- Four goods: the bundle of all four with value 4 and the singleton `{0}` with value 2 tie at
key `4`; the list position decides. -/
def tieBigFirst : Fin 2 → Finset (Fin 4) := ![Finset.univ, {0}]
def tieBigFirstV : Fin 2 → ℚ := ![4, 2]
def tieSmallFirst : Fin 2 → Finset (Fin 4) := ![{0}, Finset.univ]
def tieSmallFirstV : Fin 2 → ℚ := ![2, 4]

/-- Exercise on tied inputs: the tie-break decides, and with the singleton first the bound
`OPT² ≤ m · greedy²` holds with equality (`16 = 4 · 2²`). -/
theorem week6_tie :
    greedyPacking tieBigFirst tieBigFirstV = {0} ∧
      greedyPacking tieSmallFirst tieSmallFirstV = {0} ∧
      (∑ j ∈ ({1} : Finset (Fin 2)), tieSmallFirstV j) ^ 2 =
        Fintype.card (Fin 4) *
          (∑ w ∈ greedyPacking tieSmallFirst tieSmallFirstV, tieSmallFirstV w) ^ 2 := by
  decide +kernel

/-- Exercise 2: ranking by value per good takes the singleton (value `11/10`) and blocks the
bundle of all four goods (value 4); the square-root rule takes the bundle. -/
def perGoodS : Fin 2 → Finset (Fin 4) := ![Finset.univ, {0}]
def perGoodV : Fin 2 → ℚ := ![4, 11 / 10]

theorem week6_per_good_loses :
    greedyBy perGoodS (fun i => perGoodV i / (perGoodS i).card) = {1} ∧
      greedyPacking perGoodS perGoodV = {0} ∧
      (2 : ℚ) * (11 / 10) < 4 := by
  decide +kernel

/-! ## Fractional, integral and scaled objectives -/

/-- Week 7, exercise 2: discarding an overweight item changes the relaxation. The retained-item
fill is worth `0`, while `4/5` of the item is a fractional selection worth `8`. -/
theorem week7_discard_matters :
    fracValue [⟨5, 10⟩] (fracGreedy [⟨5, 10⟩] ℚ 4) = 0 ∧
      FracFeasible [⟨5, 10⟩] 4 (fun _ => (4 / 5 : ℚ)) ∧
      fracValue [⟨5, 10⟩] (fun _ => (4 / 5 : ℚ)) = 8 := by
  decide +kernel

/-- Week 7, exercise 3: when every density equals `ρ ≥ 0`, any fractional vector that fills the
capacity is at least as valuable as every fractional selection. -/
theorem week7_equal_density (items : List Item) (ρ : ℚ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ j, ((items.get j).value : ℚ) = ρ * (items.get j).weight) (W : ℕ)
    (y y' : Fin items.length → ℚ) (hy : fracWeight items y = W) (hy' : FracFeasible items W y') :
    fracValue items y' ≤ fracValue items y := by
  have key : ∀ x : Fin items.length → ℚ, fracValue items x = ρ * fracWeight items x := by
    intro x
    simp only [fracValue, fracWeight, Finset.mul_sum, hρ]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [key, key, hy]
  exact mul_le_mul_of_nonneg_left hy'.2 hρ0

/-- Week 8, exercise 2: an overweight item first in density order empties the prefix taken over
all positions; with preprocessing the rule takes the four unit items. -/
def overweightFirst : List Item := [⟨5, 100⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]

theorem week8_overweight_first :
    densityPrefix overweightFirst
        ((List.finRange overweightFirst.length).insertionSort (DensityGE overweightFirst)) 4 = ∅ ∧
      (densityHalf overweightFirst 4).value = 4 ∧ (solve overweightFirst 4).ret.value = 4 := by
  decide +kernel

/-- Week 9, exercise 2: changing only the values leaves the capacity table's count unchanged. -/
theorem week9_ex2 (items : List Item) (values : List ℕ) (W : ℕ) (h : values.length = items.length) :
    (solve ((items.zip values).map fun p => ⟨p.1.weight, p.2⟩) W).time = (solve items W).time := by
  rw [solve_time, solve_time, List.length_map, List.length_zip, h, Nat.min_self]

/-- Week 10: the Lean scheme scales by the number `N` of all input items, not by the number `n` of
items that fit. For the items `(10, 100), (1, 1)` at capacity `5` and `ε = 1/2`, `M = 1`; the
fitting item gets rounded profit `4` with `N = 2`, and would get `2` with `n = 1`; the overweight
item gets `0`. -/
theorem week10_filter_count :
    FPTAS.fitMax 5 [⟨10, 100⟩, ⟨1, 1⟩] = 1 ∧ FPTAS.scaledProfit (1 / 2) 2 5 1 ⟨1, 1⟩ = 4 ∧
      FPTAS.scaledProfit (1 / 2) 1 5 1 ⟨1, 1⟩ = 2 ∧
      FPTAS.scaledProfit (1 / 2) 2 5 1 ⟨10, 100⟩ = 0 := by
  decide +kernel

/-! ## Week 10, exercise 3: table size with a natural-number divisor -/

section Week10NaturalDivisor

open Cslib.Algorithms.Lean.TimeM.Knapsack.ProfitDP (itemWeight itemValue profitTotal)

/-- The natural-number divisor `K = ⌊ε M / n⌋₊` of week 10, exercise 3, where `M` is the largest
value of an item that fits alone and `n` the number of items. It is the divisor of the test
theorem `natural_divisor_guarantee`. -/
def week10NatDivisor (ε : ℚ) (items : List Item) (W : ℕ) : ℕ :=
  ⌊ε * (FPTAS.fitMax W items : ℚ) / items.length⌋₊

/-- The rounded profit with that divisor: `⌊v_k / K⌋` for an item that fits alone, and `0` for
an overweight item (the item keeps its position) and past the end of the list. -/
def week10NatRounded (ε : ℚ) (items : List Item) (W k : ℕ) : ℕ :=
  if itemWeight items k ≤ W then itemValue items k / week10NatDivisor ε items W else 0

/-- On the positive-scale branch `ε M / n ≥ 1` there is at least one item. -/
theorem week10_nat_length_pos {ε : ℚ} {items : List Item} {W : ℕ}
    (hscale : 1 ≤ ε * (FPTAS.fitMax W items : ℚ) / items.length) : 1 ≤ items.length := by
  rcases Nat.eq_zero_or_pos items.length with h | h
  · rw [h] at hscale; norm_num at hscale
  · exact h

/-- **Week 10, exercise 3: each rounded profit.** For `0 < ε` on the positive-scale branch
`ε M / n ≥ 1`, every rounded profit is at most `2n/ε`: an overweight item gets `0`, and an item
that fits has `v ≤ M`, `K ≥ 1` and `ε M / n ≤ 2K` because `⌊x⌋ ≥ x/2` for `x ≥ 1`. This is a size
bound only; the quality inequality is `natural_divisor_guarantee`. -/
theorem week10_nat_rounded_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : ℕ)
    (hscale : 1 ≤ ε * (FPTAS.fitMax W items : ℚ) / items.length) (k : ℕ) :
    (week10NatRounded ε items W k : ℚ) ≤ 2 * items.length / ε := by
  have hn : (0 : ℚ) < items.length := by exact_mod_cast week10_nat_length_pos hscale
  unfold week10NatRounded
  split
  · rename_i hw
    set x : ℚ := ε * (FPTAS.fitMax W items : ℚ) / items.length with hx
    set K := week10NatDivisor ε items W
    have hK : 1 ≤ K := Nat.le_floor (by simpa using hscale)
    have hKpos : (0 : ℚ) < K := by exact_mod_cast hK
    have hKx : (K : ℚ) = (⌊x⌋₊ : ℚ) := rfl
    have hx2 : x ≤ 2 * K := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℚ) ≤ K := by exact_mod_cast hK
      rw [← hKx] at h1
      linarith
    have hv : (itemValue items k : ℚ) ≤ FPTAS.fitMax W items := by
      rcases Nat.lt_or_ge k items.length with hk | hk
      · have := FPTAS.value_le_fitMaxN W items items.length k hk hw
        exact_mod_cast this
      · simp [itemValue, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    have hnx : (items.length : ℚ) * x = ε * FPTAS.fitMax W items := by
      rw [hx]; field_simp
    calc ((itemValue items k / K : ℕ) : ℚ) ≤ (itemValue items k : ℚ) / K := Nat.cast_div_le
      _ ≤ 2 * items.length / ε := by
          rw [div_le_div_iff₀ hKpos hε]
          nlinarith [mul_le_mul_of_nonneg_left hv hε.le, mul_le_mul_of_nonneg_left hx2 hn.le]
  · push_cast; positivity

/-- **Week 10, exercise 3: the rounded profit sum.** `P' = Σ_{k < n} p'_k ≤ 2n²/ε`, where `P'` is
the sum of the actual rounded profits of all `n` positions, overweight positions contributing `0`.
No optimality of a rounded selection is assumed. -/
theorem week10_nat_profit_sum_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : ℕ)
    (hscale : 1 ≤ ε * (FPTAS.fitMax W items : ℚ) / items.length) :
    (profitTotal (week10NatRounded ε items W) items.length : ℚ) ≤
      2 * (items.length : ℚ) ^ 2 / ε := by
  unfold profitTotal
  push_cast
  calc ∑ k ∈ Finset.range items.length, (week10NatRounded ε items W k : ℚ)
      ≤ ∑ _k ∈ Finset.range items.length, 2 * (items.length : ℚ) / ε :=
        Finset.sum_le_sum fun k _ => week10_nat_rounded_le hε items W hscale k
    _ = 2 * (items.length : ℚ) ^ 2 / ε := by simp; ring

/-- **Week 10, exercise 3: the dense table.** The profit table for these rounded profits has
`n + 1` rows of `P' + 1` cells, and on the positive-scale branch with `0 < ε`,
`(n + 1)(P' + 1) ≤ (n + 1)(1 + 2n²/ε)`. -/
theorem week10_nat_cells_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : ℕ)
    (hscale : 1 ≤ ε * (FPTAS.fitMax W items : ℚ) / items.length) :
    (((items.length + 1) * (profitTotal (week10NatRounded ε items W) items.length + 1) : ℕ) : ℚ) ≤
      (items.length + 1) * (1 + 2 * (items.length : ℚ) ^ 2 / ε) := by
  have h := week10_nat_profit_sum_le hε items W hscale
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- **Week 10, exercise 3: `O(n³/ε)`.** For `0 < ε ≤ 1` on the positive-scale branch (so
`n ≥ 1`), the table has at most `6 n³/ε` cells. -/
theorem week10_nat_cells_le_cubic {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1) (items : List Item) (W : ℕ)
    (hscale : 1 ≤ ε * (FPTAS.fitMax W items : ℚ) / items.length) :
    (((items.length + 1) * (profitTotal (week10NatRounded ε items W) items.length + 1) : ℕ) : ℚ) ≤
      6 * (items.length : ℚ) ^ 3 / ε := by
  have h := week10_nat_cells_le hε items W hscale
  have hn : (1 : ℚ) ≤ items.length := by exact_mod_cast week10_nat_length_pos hscale
  set n : ℚ := (items.length : ℚ)
  have ht : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hdiv : ∀ y : ℚ, y / ε = y * (1 / ε) := fun y => by ring
  rw [hdiv] at h ⊢
  have h1 : n + 1 ≤ 2 * n := by linarith
  have h2 : 1 + 2 * n ^ 2 * (1 / ε) ≤ 3 * n ^ 2 * (1 / ε) := by nlinarith
  calc _ ≤ (n + 1) * (1 + 2 * n ^ 2 * (1 / ε)) := h
    _ ≤ (2 * n) * (3 * n ^ 2 * (1 / ε)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 6 * n ^ 3 * (1 / ε) := by ring

/-- The rounded profits written into an array, one entry per position. -/
def week10NatProfits (ε : ℚ) (items : List Item) (W : ℕ) : Array ℕ :=
  ((List.range items.length).map (week10NatRounded ε items W)).toArray

/-- **Week 10, exercise 3: the bound is about the actual table.** Run on the weights of the items
and the array of rounded profits, the profit-indexed program computes exactly the profit sum
`P'` above and fills a table of `n + 1` rows of `P' + 1` cells. This is a statement about the
table size, not about the running time of a separately implemented filtered solver. -/
theorem week10_nat_table_shape (ε : ℚ) (items : List Item) (W : ℕ) :
    let ws := (ProfitDP.loadItems #[] #[] items).ret.1
    let ps := week10NatProfits ε items W
    let P := profitTotal (week10NatRounded ε items W) items.length
    (ProfitDP.sumArr ps items.length).ret = P ∧
      (ProfitDP.buildTable ws ps P items.length).ret.size = items.length + 1 ∧
      ∀ j ≤ items.length, ((ProfitDP.buildTable ws ps P items.length).ret[j]?.getD #[]).size =
        P + 1 := by
  intro ws ps P
  have hps : ∀ i < items.length, ps[i]?.getD 0 = week10NatRounded ε items W i := by
    intro i hi
    simp [ps, week10NatProfits, List.getElem?_range hi]
  have htab := ProfitDP.buildTable_ret items ws ps P (ProfitDP.loadItems_weight items)
    items.length
  refine ⟨?_, by rw [htab]; simp, fun j hj => ?_⟩
  · rw [ProfitDP.sumArr_ret]
    exact Finset.sum_congr rfl fun i hi => hps i (Finset.mem_range.mp hi)
  · rw [htab]
    simp [List.getElem?_range (show j < items.length + 1 by omega), ProfitDP.specRow]

/-- The five items of week 10, exercise 1. -/
def week10Five : List Item := [⟨3, 50⟩, ⟨4, 60⟩, ⟨5, 70⟩, ⟨2, 33⟩, ⟨6, 85⟩]

/-- Non-vacuity: at `ε = 1/2` and capacity `10`, `ε M / n = 17/2 ≥ 1`, `K = 8`, the rounded
profits are `6, 7, 8, 4, 10` with sum `35 ≤ 2 · 25 / (1/2) = 100`, and the table has
`6 · 36 = 216` cells, below `6 · 101 = 606` and `6 · 125 / (1/2) = 1500`. -/
theorem week10_nat_five :
    (1 : ℚ) ≤ (1 / 2) * (FPTAS.fitMax 10 week10Five : ℚ) / week10Five.length ∧
      week10NatDivisor (1 / 2) week10Five 10 = 8 ∧
      (List.range 5).map (week10NatRounded (1 / 2) week10Five 10) = [6, 7, 8, 4, 10] ∧
      profitTotal (week10NatRounded (1 / 2) week10Five 10) week10Five.length = 35 ∧
      (week10Five.length + 1) *
        (profitTotal (week10NatRounded (1 / 2) week10Five 10) week10Five.length + 1) = 216 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have : FPTAS.fitMax 10 week10Five = 85 := by decide +kernel
  rw [this]; norm_num [week10Five]

example : (((week10Five.length + 1) *
    (profitTotal (week10NatRounded (1 / 2) week10Five 10) week10Five.length + 1) : ℕ) : ℚ) ≤
      6 * (week10Five.length : ℚ) ^ 3 / (1 / 2) :=
  week10_nat_cells_le_cubic (by norm_num) (by norm_num) week10Five 10 week10_nat_five.1

/-- Negative control: the factor `2` cannot be dropped. One item `(1, 3)`, capacity `1`,
`ε = 1/2`: `ε M / n = 3/2`, `K = 1`, and the rounded profit `3` exceeds `n/ε = 2`. -/
theorem week10_nat_factor_two_needed :
    (1 : ℚ) ≤ (1 / 2) * (FPTAS.fitMax 1 [⟨1, 3⟩] : ℚ) / ([⟨1, 3⟩] : List Item).length ∧
      week10NatRounded (1 / 2) [⟨1, 3⟩] 1 0 = 3 ∧
      (1 : ℚ) / (1 / 2) < 3 := by
  refine ⟨?_, by decide +kernel, by norm_num⟩
  have : FPTAS.fitMax 1 [⟨1, 3⟩] = 3 := by decide +kernel
  rw [this]; norm_num

/-- Negative control: the cubic form needs `ε ≤ 1`. One item `(1, 1)`, capacity `1`, `ε = 4`:
the positive-scale hypothesis holds, the table has `2` cells, and `6 · 1³ / 4 < 2`. -/
theorem week10_nat_cubic_needs_eps_le_one :
    (1 : ℚ) ≤ 4 * (FPTAS.fitMax 1 [⟨1, 1⟩] : ℚ) / ([⟨1, 1⟩] : List Item).length ∧
      (([⟨1, 1⟩] : List Item).length + 1) *
        (profitTotal (week10NatRounded 4 [⟨1, 1⟩] 1) 1 + 1) = 2 ∧
      6 * (1 : ℚ) ^ 3 / 4 < 2 := by
  refine ⟨?_, by decide +kernel, by norm_num⟩
  have : FPTAS.fitMax 1 [⟨1, 1⟩] = 1 := by decide +kernel
  rw [this]; norm_num

/-- Negative control: with no items the table still has one cell while `6 · 0³/ε = 0`; the
positive-scale hypothesis excludes this case (`ε M / n = 0` with Lean's `x / 0 = 0`). -/
theorem week10_nat_empty_excluded (ε : ℚ) :
    ¬ (1 : ℚ) ≤ ε * (FPTAS.fitMax 0 ([] : List Item) : ℚ) / ([] : List Item).length ∧
      (([] : List Item).length + 1) * (profitTotal (week10NatRounded ε [] 0) 0 + 1) = 1 := by
  refine ⟨by simp, by simp [profitTotal]⟩

end Week10NaturalDivisor

/-! ## Random cuts and independent runs -/

open Cslib.Algorithms.Lean.MaxCut MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Combinatorics.RandomSubset

/-- Unit weights on the edges of the triangle `⊤ : SimpleGraph (Fin 3)`. -/
abbrev triW : Sym2 (Fin 3) → ℚ := fun _ => 1

/-- Week 13, exercise 2: on the `8` equally likely assignments each edge is cut by `4` (probability
`1/2`), two given edges are both cut by `2` (probability `1/4`, so pairwise independent), all three
are never cut together (probability `0 ≠ 1/8`, so not jointly independent), and two assignments
cut nothing. -/
theorem week13_not_jointly_independent :
    (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 1).card = 4 ∧
      (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 1 ∧ x 1 ≠ x 2).card = 2 ∧
      (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2).card = 0 ∧
      (Finset.univ.filter fun x : Fin 3 → Bool =>
        cutWeight (⊤ : SimpleGraph (Fin 3)) triW x = 0).card = 2 := by
  decide +kernel

/-- Week 12, exercise 1: a uniform cut of the triangle is empty, that is, all three bits are
equal, with probability exactly `1/4`. -/
theorem week12_triangle_empty :
    (fairLaw (Fin 3)).real {x | x 0 = x 1 ∧ x 1 = x 2} = 1 / 4 := by
  rw [measureReal_def, fairLaw_eq_uniformOn, ProbabilityTheory.uniformOn_univ]
  have hfin : ({x : Fin 3 → Bool | x 0 = x 1 ∧ x 1 = x 2} : Set (Fin 3 → Bool)) =
      ↑(Finset.univ.filter fun x : Fin 3 → Bool => x 0 = x 1 ∧ x 1 = x 2) := by
    ext x; simp
  rw [hfin, Measure.count_apply_finset]
  have hc : (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = x 1 ∧ x 1 = x 2).card = 2 := by
    decide
  rw [hc]
  simp
  norm_num

/-- A cut of the unit triangle is empty exactly when all three bits agree. -/
theorem emptyCut_iff_allEqual (x : Fin 3 → Bool) :
    cutWeight (⊤ : SimpleGraph (Fin 3)) triW x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  revert x
  decide +kernel

/-- Week 12: over `k` independent uniform cuts of the triangle, all are empty with probability
exactly `(1/4)^k`. The event is stated in terms of the algorithm's actual objective. -/
theorem week12_triangle_runs (k : ℕ) :
    (Measure.pi fun _ : Fin k => fairLaw (Fin 3)).real
        {ω | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 3)) triW (ω i) = 0} = (1 / 4) ^ k := by
  simp only [emptyCut_iff_allEqual]
  have hset : {ω : Fin k → Fin 3 → Bool | ∀ i, ω i 0 = ω i 1 ∧ ω i 1 = ω i 2} =
      Set.pi Set.univ fun _ => {x : Fin 3 → Bool | x 0 = x 1 ∧ x 1 = x 2} := by
    ext ω; simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, week12_triangle_empty, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ## Weeks 11–14: remaining clauses of the randomization exercises -/

/-- Week 11, exercise 1: on the unit triangle the eight assignments cut `0` edges when all three
bits agree and `2` edges otherwise. -/
theorem week11_triangle_outcomes (x : Fin 3 → Bool) :
    cutCount (⊤ : SimpleGraph (Fin 3)) x = if x 0 = x 1 ∧ x 1 = x 2 then 0 else 2 := by
  revert x
  decide

/-- Week 11, exercise 1: three vertices and no edges have expected cut weight `0` under the fair
law, for any weights. -/
theorem week11_edgeless_mean (w : Sym2 (Fin 3) → ℝ) :
    ∫ x, cutWeight (⊥ : SimpleGraph (Fin 3)) w x ∂fairLaw (Fin 3) = 0 := by
  rw [integral_cutWeight_fairLaw, div_eq_zero_iff]
  refine Or.inl (Finset.sum_eq_zero fun e he => ?_)
  simp at he

/-- Week 12: `2 exp (-x) < 1` exactly when `x > log 2`. -/
theorem two_mul_exp_neg_lt_one_iff (x : ℝ) : 2 * Real.exp (-x) < 1 ↔ Real.log 2 < x := by
  have h : 2 * Real.exp (-x) = Real.exp (Real.log 2 - x) := by
    rw [Real.exp_sub, Real.exp_log two_pos, div_eq_mul_inv, Real.exp_neg]
  rw [h, Real.exp_lt_one_iff, sub_neg]

/-- Week 12: the two-sided Hoeffding bound `2 exp (-2 n t² / (b - a)²)` is below the trivial
bound `1` exactly when `2 n t² / (b - a)² > log 2`. -/
theorem hoeffding_bound_lt_one_iff (n : ℕ) (t a b : ℝ) :
    2 * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) < 1 ↔ Real.log 2 < 2 * n * t ^ 2 / (b - a) ^ 2 := by
  rw [← two_mul_exp_neg_lt_one_iff, neg_mul, neg_mul, neg_div]

/-- Week 12, exercise 3, the case `Σ w = 0`: with nonnegative weights every cut then weighs `0`, so
for `k ≥ 1` fair runs and `t ≥ 0` the event that every run cuts at most `Σ w / 2 - t` has
probability `1` if `t = 0` and `0` if `t > 0`, while the library bound reads `exp 0 = 1`. -/
theorem week12_zero_total {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (h0 : totalWeight G w = 0) {k : ℕ}
    (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin k => fairLaw V).real
        {ω | ∀ i, cutWeight G w (ω i) ≤ totalWeight G w / 2 - t} = (if t = 0 then 1 else 0) ∧
      Real.exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) = 1 := by
  have hcut : ∀ x, cutWeight G w x = 0 := fun x =>
    le_antisymm (h0 ▸ cutWeight_le_totalWeight hw x) (cutWeight_nonneg hw x)
  refine ⟨?_, by simp [h0]⟩
  have hset : {ω : Fin k → V → Bool | ∀ i, cutWeight G w (ω i) ≤ totalWeight G w / 2 - t} =
      if t = 0 then Set.univ else ∅ := by
    ext ω
    simp only [hcut, h0, zero_div, zero_sub, Left.nonneg_neg_iff, Set.mem_ofPred_eq]
    split_ifs with h
    · simp [h]
    · simp only [Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨⟨0, hk⟩, lt_of_le_of_ne ht (Ne.symm h)⟩
  rw [hset]
  split_ifs <;> simp

/-- The three edges of the triangle, in a fixed order. -/
def triEdge : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(1, 2), s(0, 2)]

/-- The indicator that an assignment cuts edge `i` of the triangle. -/
def triCut (i : Fin 3) (x : Fin 3 → Bool) : Bool := cutsEdge x (triEdge i)

/-- Under the fair law on three bits, an event has probability `(number of assignments) / 8`. -/
private theorem fairLaw_three_real (P : (Fin 3 → Bool) → Prop) [DecidablePred P] :
    (fairLaw (Fin 3)).real {x | P x} = (Finset.univ.filter P).card / 8 := by
  rw [measureReal_def, fairLaw_eq_uniformOn, uniformOn_univ,
    show {x | P x} = ((Finset.univ.filter P : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) by
      ext; simp, Measure.count_apply_finset]
  simp

/-- Week 13, exercise 2: `triEdge` lists the three edges of the triangle, and under the fair law
each edge indicator is fair and any two of them are independent random variables. -/
theorem week13_edges_pairwise_independent :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset = Finset.univ.image triEdge ∧
      Function.Injective triEdge ∧
      (∀ i, (fairLaw (Fin 3)).real {x | triCut i x = true} = 1 / 2) ∧
      Pairwise fun i j => IndepFun (triCut i) (triCut j) (fairLaw (Fin 3)) := by
  refine ⟨by decide, by decide, fun i => ?_, fun i j hij => ?_⟩
  all_goals beta_reduce
  · rw [fairLaw_three_real]
    have : (Finset.univ.filter fun x => triCut i x = true).card = 4 := by revert i; decide
    rw [this]
    norm_num
  · rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    refine ext_iff_measureReal_singleton.2 fun ⟨a, b⟩ => ?_
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, measureReal_prod_prod,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
    simp only [Set.preimage, Set.mem_prod, Set.mem_singleton_iff]
    rw [fairLaw_three_real, fairLaw_three_real, fairLaw_three_real]
    have hcount : (Finset.univ.filter fun x => triCut i x = a ∧ triCut j x = b).card = 2 ∧
        (Finset.univ.filter fun x => triCut i x = a).card = 4 ∧
        (Finset.univ.filter fun x => triCut j x = b).card = 4 := by
      revert i j a b; decide
    rw [hcount.1, hcount.2.1, hcount.2.2]
    norm_num

/-- Week 13, exercise 2: no assignment cuts all three edges, an event of probability `0` rather
than `(1/2)³`, so the three edge indicators are not jointly independent under the fair law. -/
theorem week13_edges_not_independent :
    (fairLaw (Fin 3)).real {x | ∀ i, triCut i x = true} = 0 ∧
      ¬ iIndepFun triCut (fairLaw (Fin 3)) := by
  have hnone : (Finset.univ.filter fun x : Fin 3 → Bool => ∀ i, triCut i x = true) = ∅ := by
    decide
  refine ⟨by rw [fairLaw_three_real, hnone]; simp, fun h => ?_⟩
  have h3 := h.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {true})
    fun _ _ => measurableSet_singleton _
  have hempty : (⋂ i ∈ Finset.univ, triCut i ⁻¹' {true}) = ∅ := by
    ext x
    have := Finset.filter_eq_empty_iff.1 hnone (Finset.mem_univ x)
    simpa using this
  rw [hempty, measure_empty] at h3
  refine (Finset.prod_ne_zero_iff.2 fun i _ => ?_) h3.symm
  have hi := week13_edges_pairwise_independent.2.2.1 i
  intro h0
  rw [measureReal_def, show {x | triCut i x = true} = triCut i ⁻¹' {true} from rfl, h0] at hi
  norm_num at hi

open CSLibExt.Algorithms.Approximation.MaxSat in
/-- Week 14, exercise 1: under the fair law the clause `x₀ ∨ x₁` is satisfied with probability
`1 - (1/2)² = 3/4`. -/
theorem week14_fair_two_positive :
    clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true), (1, true)] (by decide) = 3 / 4 := by
  rw [clauseSatProb_half]
  norm_num

/-! ## Weeks 6–8: remaining exercise clauses -/

section Weeks6to8

open Cslib.Algorithms.Lean.Approximation.GreedySetPacking
open Filter Topology

/-- Week 6, exercise 1: two goods, the singleton bids `{0}` and `{1}` and the bid for both. -/
def unionS : Fin 3 → Finset (Fin 2) := ![{0}, {1}, Finset.univ]

/-- Values `1, 1, v` of the two singleton bids and of the bid for both goods. -/
def unionV {K : Type*} [One K] (v : K) : Fin 3 → K := ![1, 1, v]

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Week 6, exercise 1: the scan order. The union bid has key `v ^ 2 / 2` and the singletons key
`1`; it is scanned first exactly when `2 < v ^ 2`, and at a tie it comes last, by position. -/
theorem week6_union_order (v : K) :
    greedyOrder (sqrtDensityKey unionS (unionV v)) =
      if 2 < v ^ 2 then [2, 0, 1] else [0, 1, 2] := by
  have k0 : sqrtDensityKey unionS (unionV v) 0 = 1 := by simp [sqrtDensityKey, unionS, unionV]
  have k1 : sqrtDensityKey unionS (unionV v) 1 = 1 := by simp [sqrtDensityKey, unionS, unionV]
  have k2 : sqrtDensityKey unionS (unionV v) 2 = v ^ 2 / 2 := by
    simp [sqrtDensityKey, unionS, unionV]
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  have hiff : v ^ 2 / 2 ≤ 1 ↔ ¬2 < v ^ 2 := by
    rw [div_le_one (by norm_num : (0 : K) < 2), not_lt]
  unfold greedyOrder
  rw [hfin]
  by_cases h : 2 < v ^ 2
  · have h' : ¬v ^ 2 / 2 ≤ 1 := fun h'' => hiff.1 h'' h
    simp [k0, k1, k2, h, h']
  · simp [k0, k1, k2, h, hiff.2 h]

/-- Week 6, exercise 1, for every value `v` of the union bid: greedy takes the union when
`2 < v ^ 2`, and both singletons otherwise, including the tie `v ^ 2 = 2`. -/
theorem week6_union_greedy (v : K) :
    greedyPacking unionS (unionV v) = if 2 < v ^ 2 then {2} else {0, 1} := by
  unfold greedyPacking greedyBy greedyByList
  rw [week6_union_order]
  split_ifs <;> decide

/-- The packings of week 6, exercise 1: sets of singleton bids, or the union bid alone. -/
theorem week6_union_packings (T : Finset (Fin 3)) (hT : IsPacking unionS T) :
    T ⊆ {0, 1} ∨ T = {2} := by
  revert T
  decide

/-- Week 6, exercise 1: for `v ≤ 2` the best packing is worth `2`, the two singletons. -/
theorem week6_union_opt (v : K) (hv : v ≤ 2) :
    IsGreatest ((fun T => ∑ j ∈ T, unionV v j) '' {T | IsPacking unionS T}) 2 := by
  refine ⟨⟨{0, 1}, by decide, by simp [unionV]; norm_num⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  rcases week6_union_packings T hT with hsub | rfl
  · calc ∑ j ∈ T, unionV v j ≤ ∑ j ∈ ({0, 1} : Finset (Fin 3)), unionV v j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · simp [unionV]
            · rw [Finset.mem_singleton.1 hi]; simp [unionV]
      _ = 2 := by simp [unionV]; norm_num
  · simpa [unionV] using hv

end Field

/-- Week 6, exercise 1, the tie: at `v = √2` the keys are equal, the singletons come first by
position, and greedy takes both, worth `2`, the optimum. -/
theorem week6_union_tie : greedyPacking unionS (unionV (√2 : ℝ)) = {0, 1} := by
  rw [week6_union_greedy]
  simp

/-- Week 6, exercise 1, near `√2` with rational values: `1.415 ^ 2 > 2`, so greedy takes the
union and loses `2 / 1.415`; `1.414 ^ 2 < 2`, so greedy takes both singletons. -/
theorem week6_union_near_sqrt_two :
    greedyPacking unionS (unionV (1415 / 1000 : ℚ)) = {2} ∧
      ∑ w ∈ greedyPacking unionS (unionV (1415 / 1000 : ℚ)), unionV (1415 / 1000 : ℚ) w =
        1415 / 1000 ∧
      greedyPacking unionS (unionV (1414 / 1000 : ℚ)) = {0, 1} := by
  decide +kernel

/-- Week 6, exercise 1: as `v` decreases to `√2` from above, the ratio of the singleton packing
to the greedy value, `2 / v`, tends to `√2`. -/
theorem week6_union_ratio_tendsto :
    Tendsto (fun v : ℝ => (∑ j ∈ ({0, 1} : Finset (Fin 3)), unionV v j) /
        ∑ w ∈ greedyPacking unionS (unionV v), unionV v w) (𝓝[>] √2) (𝓝 √2) := by
  have hev : ∀ v ∈ Set.Ioi (√2), (2 : ℝ) / v = (∑ j ∈ ({0, 1} : Finset (Fin 3)), unionV v j) /
      ∑ w ∈ greedyPacking unionS (unionV v), unionV v w := by
    intro v hv
    have h2 : (2 : ℝ) < v ^ 2 :=
      (Real.sqrt_lt' ((Real.sqrt_nonneg 2).trans_lt hv)).1 hv
    rw [week6_union_greedy]
    simp [h2, unionV]
    norm_num
  have hlim : Tendsto (fun v : ℝ => 2 / v) (𝓝[>] √2) (𝓝 (2 / √2)) :=
    (tendsto_const_nhds.div tendsto_id (by positivity)).mono_left nhdsWithin_le_nhds
  rw [Real.div_sqrt] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall hev)

/-- Week 6, exercise 1: the `√m` guarantee is tight for `m = 2`. For every `c < √2` some
nonnegative value of the union bid makes the singleton packing worth more than `c` times the
greedy value. -/
theorem week6_sqrt_two_tight (c : ℝ) (hc : c < √2) :
    ∃ v : ℝ, 0 ≤ v ∧ IsPacking unionS {0, 1} ∧
      c * ∑ w ∈ greedyPacking unionS (unionV v), unionV v w <
        ∑ j ∈ ({0, 1} : Finset (Fin 3)), unionV v j := by
  have hpack : IsPacking unionS {0, 1} := by decide
  have hval : ∀ v : ℝ, ∑ j ∈ ({0, 1} : Finset (Fin 3)), unionV v j = 2 := fun v => by
    simp [unionV]; norm_num
  have hs : (0 : ℝ) < √2 := by positivity
  by_cases hc0 : c ≤ 0
  · refine ⟨2, by norm_num, hpack, ?_⟩
    rw [week6_union_greedy]
    norm_num [unionV]
    linarith
  · rw [not_le] at hc0
    have hlt : √2 < 2 / c := by
      rw [lt_div_iff₀ hc0]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set v := (√2 + 2 / c) / 2 with hv
    have hv1 : √2 < v := by rw [hv]; linarith
    have hv2 : v < 2 / c := by rw [hv]; linarith
    refine ⟨v, by linarith, hpack, ?_⟩
    rw [hval, week6_union_greedy]
    simp only [(Real.sqrt_lt' (hs.trans hv1)).1 hv1, ↓reduceIte, Finset.sum_singleton, unionV,
      Matrix.cons_val]
    calc c * v < c * (2 / c) := mul_lt_mul_of_pos_left hv2 hc0
      _ = 2 := by field_simp

/-- Week 6, exercise 2: with pairwise disjoint bundles every bid is accepted, for every
ranking. -/
theorem week6_disjoint_all_accepted {α L : Type*} [DecidableEq α] [LinearOrder L] {n : ℕ}
    (S : Fin n → Finset α) (key : Fin n → L) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    greedyBy S key = Finset.univ := by
  refine Finset.eq_univ_of_forall fun j => ?_
  rcases greedyBy_charge S key j with h | ⟨w, hw, hwj, -, -⟩
  · exact h
  · by_cases hj : w = j
    · exact hj ▸ hw
    · exact absurd (hS w j hj) hwj

/-- Week 6, exercise 2: with pairwise disjoint bundles and nonnegative values, greedy is optimal:
no set of bids is worth more. -/
theorem week6_disjoint_optimal {α K : Type*} [DecidableEq α] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (S : Fin n → Finset α) (v : Fin n → K)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hv : ∀ i, 0 ≤ v i) (T : Finset (Fin n)) :
    ∑ j ∈ T, v j ≤ ∑ w ∈ greedyPacking S v, v w := by
  rw [greedyPacking, week6_disjoint_all_accepted S _ hS]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => hv i

/-- Week 6, exercise 2: the bundle of all four goods with value `3` and three singletons with
value `6/5`. -/
def bigVsThreeS : Fin 4 → Finset (Fin 4) := ![Finset.univ, {0}, {1}, {2}]

/-- Values of the bundle of all four goods and of the three singletons. -/
def bigVsThreeV : Fin 4 → ℚ := ![3, 6 / 5, 6 / 5, 6 / 5]

/-- Week 6, exercise 2: ranking by value per good takes the three singletons (`18/5`), the
square-root rule takes the big bundle (`3`). -/
theorem week6_rankings_differ :
    greedyBy bigVsThreeS (fun i => bigVsThreeV i / (bigVsThreeS i).card) = {1, 2, 3} ∧
      ∑ w ∈ greedyBy bigVsThreeS (fun i => bigVsThreeV i / (bigVsThreeS i).card),
        bigVsThreeV w = 18 / 5 ∧
      greedyPacking bigVsThreeS bigVsThreeV = {0} ∧
      ∑ w ∈ greedyPacking bigVsThreeS bigVsThreeV, bigVsThreeV w = 3 := by
  decide +kernel

/-- Week 7, exercise 1: items `(1, 1), (2, 2)` and capacity `5`. Everything fits, so there is no
break item: the fill takes both items whole, worth `3`, and no fractional selection is worth
more. -/
theorem week7_no_break :
    fracGreedy [⟨1, 1⟩, ⟨2, 2⟩] ℚ 5 = ![1, 1] ∧
      fracValue [⟨1, 1⟩, ⟨2, 2⟩] (fracGreedy [⟨1, 1⟩, ⟨2, 2⟩] ℚ 5) = 3 ∧
      ∀ y : Fin 2 → ℚ, FracFeasible [⟨1, 1⟩, ⟨2, 2⟩] 5 y → fracValue [⟨1, 1⟩, ⟨2, 2⟩] y ≤ 3 := by
  have hfill : fracGreedy [⟨1, 1⟩, ⟨2, 2⟩] ℚ 5 = ![1, 1] := by decide +kernel
  have hval : fracValue [⟨1, 1⟩, ⟨2, 2⟩] (fracGreedy [⟨1, 1⟩, ⟨2, 2⟩] ℚ 5) = 3 := by
    decide +kernel
  refine ⟨hfill, hval, fun y hy => ?_⟩
  rw [← hval]
  exact fracGreedy_optimal_of_forall_le [⟨1, 1⟩, ⟨2, 2⟩] (by decide) 5 (by decide) y hy

/-- Week 7, exercise 1: two items `(2, 2)` and capacity `3`. Either order takes one item whole
and half of the other, worth `3`; the density order is the index order. The certificate
`ρ = 1`, `z = 0` bounds every fractional selection by `ρ W = 3`. -/
theorem week7_equal_pair :
    densityOrder [⟨2, 2⟩, ⟨2, 2⟩] 3 = [0, 1] ∧
      fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [0, 1] 3 = ![1, 1 / 2] ∧
      fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [1, 0] 3 = ![1 / 2, 1] ∧
      fracValue [⟨2, 2⟩, ⟨2, 2⟩] (fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [0, 1] 3) = 3 ∧
      fracValue [⟨2, 2⟩, ⟨2, 2⟩] (fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [1, 0] 3) = 3 ∧
      ∀ y : Fin 2 → ℚ, FracFeasible [⟨2, 2⟩, ⟨2, 2⟩] 3 y → fracValue [⟨2, 2⟩, ⟨2, 2⟩] y ≤ 3 := by
  have hval : fracValue [⟨2, 2⟩, ⟨2, 2⟩] (fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [0, 1] 3) = 3 := by
    decide +kernel
  have hw : fracWeight [⟨2, 2⟩, ⟨2, 2⟩] (fracFill [⟨2, 2⟩, ⟨2, 2⟩] ℚ [0, 1] 3) = (3 : ℕ) := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, hval, by decide +kernel,
    fun y hy => ?_⟩
  rw [← hval]
  exact week7_equal_density [⟨2, 2⟩, ⟨2, 2⟩] 1 zero_le_one (by decide +kernel) 3 _ y hw hy

/-- Week 7, exercise 2: without discarding, the fractional optimum of the item `(5, 10)` at
capacity `4` is exactly `8`. -/
theorem week7_unrestricted_optimum :
    IsGreatest {r : ℚ | ∃ x, FracFeasible [⟨5, 10⟩] 4 x ∧ fracValue [⟨5, 10⟩] x = r} 8 := by
  refine ⟨⟨fun _ => 4 / 5, by decide +kernel, by decide +kernel⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have key : fracValue [⟨5, 10⟩] x = 2 * fracWeight [⟨5, 10⟩] x := by
    simp only [fracWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    norm_num
    ring
  have hw := hx.2
  push_cast at hw
  linarith

/-- Week 8, exercise 2, the wrong variant on the five-item case: over all positions the prefix
is empty (value `0`), the best feasible singleton is worth `1`, so the variant returns `1`, and
`2 · 1 < 4`, the optimum. -/
theorem week8_overweight_first_variant :
    totalValue overweightFirst (densityPrefix overweightFirst
        ((List.finRange overweightFirst.length).insertionSort (DensityGE overweightFirst)) 4) = 0 ∧
      totalValue overweightFirst (bestSingleton overweightFirst 4) = 1 ∧
      max (totalValue overweightFirst (densityPrefix overweightFirst
          ((List.finRange overweightFirst.length).insertionSort (DensityGE overweightFirst)) 4))
        (totalValue overweightFirst (bestSingleton overweightFirst 4)) = 1 ∧
      2 * 1 < (solve overweightFirst 4).ret.value := by
  decide +kernel

end Weeks6to8

end AtlasTeaching.EconCS.Exercises
