/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/v4.29.1/ErdosProblems/Erdos904.lean` (plby/lean-proofs, commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e):
No license file is present in the source repository.
Authors: Aristotle, Parcly Taxel.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/904.lean` (google-deepmind/formal-conjectures, commit
4e69891d4cf600e72107fb8a41927fa323465f5d):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 904
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Set.Finite.List

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem904Wanted

/-!
# Erdős Problem 904

Dense graphs hold high-degree `r`-cliques: for `2 ≤ r ≤ n`, a graph on `n`
vertices with at least as many edges as the Turán graph `T(n, r)` holds an
`r`-clique whose degrees sum to at least `2 * r * m / n`, where `m` is the
number of edges.

The proof follows Bollobás and Nikiforov [BoNi05]: greedy cliques give a
maximal `𝔓`-sequence, and degree-sum accounting over its vertex partition
bounds the edges, which forces a high-degree initial segment.

## Main declarations

* `n`: the fixed number of vertices of the graph.
* `turanNumber`: the Turán number, the edges of `T(n, r)`.
* `conjecture`: dense graphs hold high-degree `r`-cliques.
* `conjecture_holds`: proof of `conjecture`.

## References

* [BoNi05] B. Bollobas and V. Nikiforov, The Sum of Degrees in Cliques,
  Electron. J. Combin. 12 (2005) N21, https://doi.org/10.37236/1988
* plby/lean-proofs Erdos904.lean at 8822f7d,
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos904.lean
* Erdos Problems #904, https://www.erdosproblems.com/904
-/

/-- The fixed number of vertices `n` of the graph. -/
abbrev n (V : Type*) [Fintype V] : ℕ := Fintype.card V

/-- The Turán number: edges of the Turán graph `T(n, r)`. -/
abbrev turanNumber (n r : ℕ) : ℕ := (SimpleGraph.turanGraph n r).edgeFinset.card

/-- Dense graphs hold high-degree `r`-cliques. -/
def conjecture : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (_hr : r ∈ Set.Icc 2 (n V)) (_hm : turanNumber (n V) r ≤ G.edgeFinset.card),
    ∃ s, G.IsNClique r s ∧ 2 * r * G.edgeFinset.card ≤ n V * ∑ v ∈ s, G.degree v

open List Finset

private lemma Fin.sum_univ_sub {n : ℕ} (f : Fin (n + 1) → ℕ)
    (hf : ∀ i : Fin n, f i.succ ≤ f i.castSucc) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  rw [← Fin.antitone_iff_succ_le] at hf
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (f ∘ Fin.succ) (hf.comp_monotone Fin.strictMono_succ.monotone)
    simp only [Function.comp_apply, ← Fin.castSucc_succ] at ih
    rw [Fin.sum_univ_succ, ih, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last]
    simp only [Nat.succ_eq_add_one]
    have := hf (show 0 ≤ 1 by lia)
    have := hf (show 1 ≤ Fin.last (n + 1) by rw [Fin.le_iff_val_le_val]; simp)
    grind

namespace SimpleGraph

/-- `IsGreedyClique G l` means `l` is a possible partial output of Faudree's algorithm `𝔓`. -/
private inductive IsGreedyClique {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Prop
  | nil : IsGreedyClique G []
  | append_singleton (l : List V) (gc : IsGreedyClique G l) (v : V)
      (hmax : MaximalFor (∀ w ∈ l, G.Adj w ·) (G.degree ·) v) : IsGreedyClique G (l ++ [v])

/-- `IsPSequence G l` means `l` is a possible final output of Faudree's algorithm `𝔓`
aka `𝔓`-sequence. -/
private def IsPSequence {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) : Prop :=
  IsGreedyClique G l ∧ ∀ v, ∃ w ∈ l, ¬G.Adj w v

/-- The smallest 0-index `i` such that `l`'s prefix **up to and including** `i` satisfies
`∑ v ∈ prefix, d(v) ≤ (len(prefix) - 1) * n`. Returns `l.length` if no such `i` exists,
in which case, when `V` is nonempty, `l` cannot be a `𝔓`-sequence
(see `not_isPSequence_of_qIndex_eq_length`).

This number plus one is `q` in the paper. -/
private def qIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    ℕ :=
  (List.range l.length).findIdx fun i ↦ (l.take (i + 1) |>.map (G.degree ·) |>.sum) ≤ i * n V

/-- The 0-index of the first vertex in `l` not adjacent to `v`, capped at `qIndex G l`.
Equivalence classes form the partition `V_i` in section 2 of the paper. -/
private def qClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V)
    (v : V) : Fin (qIndex G l + 1) :=
  ⟨min (l.findIdx (¬G.Adj · v)) (qIndex G l), by grind⟩

/-- The 0-index of the first vertex in `l` not adjacent to `v`, capped at `l.length - 1`.
Equivalence classes form the partition `V_i` in section 3 of the paper. -/
private def lengthClass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {l : List V}
    (hl : l.length ≠ 0) (v : V) : Fin l.length :=
  ⟨min (l.findIdx (¬G.Adj · v)) (l.length - 1), by grind⟩

/-- Introduced by Aristotle -/
private lemma adj_take_of_qClass {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {v : V} {c : ℕ} (hc : qClass G l v = c) :
    ∀ w ∈ l.take c, G.Adj w v := by
  grind [mem_iff_getElem, qClass]

private lemma adj_take_of_lengthClass {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {v : V} {c : Fin l.length} (hc : lengthClass G c.pos.ne' v = c) :
    ∀ w ∈ l.take c, G.Adj w v := by
  grind [mem_iff_getElem, lengthClass]

/-- Proved by Aristotle -/
private lemma card_lengthClass_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {c : Fin l.length} (hl : l.length ≠ 0) (hc : c ≠ ⟨l.length - 1, by lia⟩) :
    #{v | lengthClass G hl v = c} ≤ n V - G.degree l[c] := by
  have : #{v | ¬G.Adj l[c] v} = n V - G.degree l[c] := by
    classical rw [← compl_filter, card_compl, ← Nat.cast_id (G.degree l[c]),
      G.degree_eq_sum_if_adj, sum_boole, Nat.cast_id]
  rw [← this]
  refine card_le_card fun v mv ↦ ?_
  rw [mem_filter_univ] at mv ⊢
  grind [lengthClass]

namespace IsGreedyClique

/-- Proved by Aristotle -/
private lemma isPrefix {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    (gc : IsGreedyClique G l) {l' : List V} (hl' : l' <+: l) : IsGreedyClique G l' := by
  induction gc generalizing l' with
  | nil =>
    rw [prefix_nil] at hl'
    simp [hl', nil]
  | append_singleton l gc v hmax ih =>
    rw [prefix_concat_iff] at hl'
    obtain rfl | hl' := hl'
    · exact gc.append_singleton l v hmax
    · exact ih hl'

private lemma take {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    (gc : IsGreedyClique G l) {r : ℕ} : IsGreedyClique G (l.take r) := gc.isPrefix
    (take_prefix ..)

private lemma pairwise_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) : l.Pairwise G.Adj := by
  induction gc with
  | nil => exact Pairwise.nil
  | append_singleton l gc v hmax ih => simpa [pairwise_append] using ⟨ih, hmax.prop⟩

private lemma nodup {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    (gc : IsGreedyClique G l) : l.Nodup := by
  rw [nodup_iff_pairwise_ne]
  exact gc.pairwise_adj.imp fun h ↦ h.ne

/-- Introduced by Aristotle -/
private lemma degree_le_of_adj_all {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) {v : V} (hadj : ∀ w ∈ l, G.Adj w v) :
    ∀ w ∈ l, G.degree v ≤ G.degree w := by
  induction gc with
  | nil => simp
  | append_singleton l gc w hmax ih =>
    simp_rw [mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at hadj ⊢
    exact ⟨ih hadj.1, hmax.le hadj.1⟩

/-- Proved by Aristotle -/
private lemma degree_antitone {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) : l.Pairwise (G.degree · ≥ G.degree ·) := by
  induction gc with
  | nil => exact Pairwise.nil
  | append_singleton l gc v hmax ih =>
    refine pairwise_append.mpr ⟨ih, pairwise_singleton .., ?_⟩
    simp_rw [List.mem_singleton, forall_eq]
    exact gc.degree_le_of_adj_all hmax.prop

/-- Introduced by Aristotle -/
private lemma qClass_getElem_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) {c : ℕ} (hc : c < l.length) (hcq : c ≤ qIndex G l) :
    qClass G l l[c] = ⟨c, by lia⟩ := by
  suffices l.findIdx (¬G.Adj · l[c]) = c by
    rw [qClass, Fin.mk.injEq, this]
    exact min_eq_left hcq
  simp_rw [findIdx_eq hc, decide_eq_true_eq, _root_.SimpleGraph.irrefl, not_false_eq_true, true_and]
  intro i hi
  rw [decide_not, Bool.not_eq_false_eq_eq_true, decide_eq_true_eq]
  exact (pairwise_iff_get.mp gc.pairwise_adj) _ _ hi

/-- Introduced by Aristotle -/
private lemma maximalFor_take {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) {c : ℕ} (hc : c < l.length) :
    MaximalFor (∀ w ∈ l.take c, G.Adj w ·) (G.degree ·) l[c] := by
  induction gc generalizing c with
  | nil => tauto
  | append_singleton l gc v hmax ih =>
    rw [length_append, length_singleton, Nat.lt_add_one_iff] at hc
    obtain rfl | h := hc.eq_or_lt
    · simpa using hmax
    · rw [getElem_append_left h, take_append_of_le_length hc]
      exact ih h

private lemma lengthClass_getElem_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} (gc : IsGreedyClique G l) {c : Fin l.length} : lengthClass G
    c.pos.ne' l[c] = c := by
  suffices l.findIdx (¬G.Adj · l[c]) = c by
    rw [lengthClass, Fin.mk.injEq, this]
    exact min_eq_left (by lia)
  simp_rw [findIdx_eq c.2, Fin.getElem_fin, _root_.SimpleGraph.irrefl, not_false_eq_true,
    decide_true, true_and, decide_not, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
  exact fun i hi ↦ (pairwise_iff_get.mp gc.pairwise_adj) _ _ hi

private lemma maximalFor_lengthClass_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} (gc : IsGreedyClique G l) {c : Fin l.length} :
    MaximalFor (lengthClass G c.pos.ne' · = c) (G.degree ·) l[c] :=
  ⟨gc.lengthClass_getElem_eq,
    fun _ hv _ ↦ (gc.maximalFor_take c.2).le (adj_take_of_lengthClass hv)⟩

private lemma equation_15half {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l) (hl : l.length ≠ 0) :
    let z : Fin l.length := ⟨l.length - 1, by grind⟩
    let s := ∑ c : Fin l.length, (G.degree l[c] : ℤ)
    2 * #G.edgeFinset ≤ n V * s - ∑ c : Fin l.length, (G.degree l[c] ^ 2 : ℤ) +
      G.degree l[z] * (s - n V * (l.length - 1)) := by
  extract_lets z s
  calc
    _ ≤ ∑ c, #{v | lengthClass G hl v = c} * (G.degree l[c] : ℤ) := by
      norm_cast
      rw [← _root_.SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← sum_fiberwise _ (lengthClass G hl ·)]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun v cv ↦ ?_
      rw [mem_filter_univ] at cv
      exact gc.maximalFor_lengthClass_self.le cv
    _ ≤ n V * G.degree l[z] +
        ∑ c ∈ {z}ᶜ, (n V - G.degree l[c]) * (G.degree l[c] - G.degree l[z] : ℤ) := by
      conv_lhs =>
        enter [2, c]
        rw [← sub_add_cancel (G.degree l[c] : ℤ) (G.degree l[z]), mul_add]
      rw [sum_add_distrib, Fintype.sum_eq_add_sum_compl z, sub_self, mul_zero, zero_add, add_comm]
      have n_eq : n V = ∑ c, #{v | lengthClass G hl v = c} := by
        rw [n, Fintype.card_eq_sum_ones, ← sum_fiberwise _ (lengthClass G hl ·)]
        simp
      nth_rw 1 [n_eq, Nat.cast_sum, sum_mul]
      refine add_le_add_right (Finset.sum_le_sum fun c hc ↦ ?_) _
      rw [mem_compl, Finset.mem_singleton] at hc
      replace hc : c < z := by grind
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · rw [← Nat.cast_sub (G.degree_lt_card_verts _).le, Nat.cast_le]
        exact card_lengthClass_le hl hc.ne
      · rw [sub_nonneg, Nat.cast_le]
        have := gc.degree_antitone
        rw [pairwise_iff_get] at this
        exact this _ _ hc
    _ = _ := by
      conv_lhs =>
        simp only [mul_sub, sub_mul (n V : ℤ), ← sq, sum_sub_distrib]
      rw [sub_sub, ← add_sub_assoc,
        ← Fintype.sum_eq_add_sum_compl (f := fun c ↦ (n V : ℤ) * G.degree l[c]), ← mul_sum,
        sum_const]
      have cc : #{z}ᶜ = l.length - 1 := by rw [card_compl, card_singleton, Fintype.card_fin]
      rw [cc, Int.nsmul_eq_mul, Nat.cast_pred (Nat.zero_lt_of_ne_zero hl),
        ← add_sub_cancel_right (∑ c ∈ {z}ᶜ, _ ^ 2) (G.degree l[z] ^ 2 : ℤ),
        ← Fintype.sum_eq_sum_compl_add (f := fun c ↦ (G.degree l[c] ^ 2 : ℤ)), sub_sub,
        add_sub_left_comm, ← sub_sub, sub_eq_add_neg, neg_sub]
      congr
      rw [sq, ← sum_mul, ← add_mul, ← mul_assoc, ← sub_mul, mul_comm _ (n V : ℤ),
        ← Fintype.sum_eq_add_sum_compl (f := fun c ↦ (G.degree l[c] : ℤ)), mul_comm]

private theorem equation_16 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (gc : IsGreedyClique G l)
    (h : n V * (l.length - 1) ≤ ∑ c : Fin l.length, G.degree l[c]) :
    2 * #G.edgeFinset * l.length ≤ n V * ∑ c : Fin l.length, G.degree l[c] := by
  obtain hl | hl := eq_or_ne l.length 0
  · simp [hl]
  zify
  let z : Fin l.length := ⟨l.length - 1, by grind⟩
  let s := ∑ c : Fin l.length, (G.degree l[c] : ℤ)
  calc
    _ ≤ (n V * s - ∑ c : Fin l.length, (G.degree l[c] ^ 2 : ℤ) +
        G.degree l[z] * (s - n V * (l.length - 1))) * l.length :=
      mul_le_mul_of_nonneg_right (gc.equation_15half hl) (by simp)
    _ ≤ n V * s * l.length - s ^ 2 + s * (s - n V * (l.length - 1)) := by
      rw [add_mul, sub_mul, mul_right_comm (G.degree l[z] : ℤ)]
      gcongr <;> unfold s
      · rw [mul_comm]
        conv_rhs =>
          enter [1]
          rw [← Fintype.card_fin l.length]
        exact sq_sum_le_card_mul_sum_sq
      · rwa [sub_nonneg, ← Nat.cast_pred (Nat.zero_lt_of_ne_zero hl), ← Nat.cast_mul,
          ← Nat.cast_sum, Nat.cast_le]
      · have rearr : ∑ c : Fin l.length, (G.degree l[z] : ℤ) = G.degree l[z] * l.length := by
          simp [mul_comm]
        rw [← rearr]
        norm_cast
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have : Std.Refl (G.degree · ≥ G.degree ·) := ⟨fun _ ↦ le_rfl⟩
        exact gc.degree_antitone.rel_get_of_le (by grind)
    _ = _ := by ring

end IsGreedyClique

section

private lemma nil_not_isPSequence {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] : ¬IsPSequence G [] := by simp [IsPSequence]

private lemma not_isPSequence_of_qIndex_eq_length {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} [Nonempty V] (hl : qIndex G l = l.length) : ¬IsPSequence G l
    := by
  obtain rfl | nl := eq_or_ne l []
  · exact nil_not_isPSequence
  rw [← length_pos_iff] at nl
  rw [← length_range (n := l.length), qIndex, findIdx_eq_length] at hl
  simp only [List.mem_range, decide_eq_false_iff_not, not_le] at hl
  specialize hl (l.length - 1) (by lia)
  rw [Nat.sub_one_add_one nl.ne', take_length, ← Fin.sum_univ_fun_getElem] at hl
  contrapose! hl
  replace hl := hl.2
  have hdeg : ∀ i, G.degree i = ∑ j, if G.Adj i j then 1 else 0 :=
    fun i ↦ by exact_mod_cast G.degree_eq_sum_if_adj i
  simp_rw [hdeg]
  rw [sum_comm]
  simp_rw [sum_boole, Nat.cast_id,
    show (l.length - 1) * n V = ∑ v : V, (l.length - 1) by simp [mul_comm]]
  refine sum_le_sum fun v _ ↦ ?_
  obtain ⟨w, mw, hw⟩ := hl v
  rw [mem_iff_getElem] at mw
  obtain ⟨i, li, rfl⟩ := mw
  have hsub : ({x : Fin l.length | G.Adj l[x] v} : Finset _) ⊆ {⟨i, li⟩}ᶜ := by
    intro x hx
    rw [mem_filter_univ] at hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hw hx
  calc #{x : Fin l.length | G.Adj l[x] v}
      ≤ #({⟨i, li⟩}ᶜ : Finset (Fin l.length)) := card_le_card hsub
    _ = l.length - 1 := by rw [card_compl, card_singleton, Fintype.card_fin]

namespace IsPSequence

private lemma qIndex_lt_length {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) : qIndex G l < l.length := by
  contrapose! pl
  refine not_isPSequence_of_qIndex_eq_length (le_antisymm ?_ pl)
  rw [← length_range (n := l.length)]
  exact findIdx_le_length

/-- Get the `c`-th vertex of a `𝔓`-sequence, up to index `q`.
This is a shorthand to avoid having to provide the in-bounds proof every time. -/
private def get {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    [Nonempty V] (pl : IsPSequence G l) (c : Fin (qIndex G l + 1)) : V :=
  l[c]'(by grind [pl.qIndex_lt_length])

private lemma sum_degree_get_le_mul {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) : ∑ i, G.degree (pl.get i) ≤ qIndex G l * n
    V := by
  have key := pl.qIndex_lt_length
  rw [← length_range (n := l.length)] at key
  simp only [qIndex] at key
  have hfound := findIdx_getElem (w := key)
  rw [getElem_range key] at hfound
  simp only [decide_eq_true_eq] at hfound
  change ((l.take (qIndex G l + 1)).map (G.degree ·)).sum ≤ qIndex G l * n V at hfound
  convert hfound
  rw [Fin.sum_univ_def]
  congr 1
  refine ext_get (by simp [pl.qIndex_lt_length]) fun i hi1 hi2 ↦ ?_
  simp only [get_eq_getElem, getElem_map]
  have hb : i < (List.finRange (qIndex G l + 1)).length := by simpa using hi1
  have hi2' : i < (l.take (qIndex G l + 1)).length := by simpa using hi2
  have hXi : ↑((List.finRange (qIndex G l + 1))[i]'hb) = i := by
    rw [List.getElem_finRange hb, Fin.val_cast]
  have hv : pl.get ((List.finRange (qIndex G l + 1))[i]'hb)
      = (l.take (qIndex G l + 1))[i]'hi2' := by
    simp only [get, Fin.getElem_fin, getElem_take]
    simp only [hXi]
  rw [hv]

private lemma mul_lt_sum_degree_get {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) {s : ℕ} (hs : s < qIndex G l) :
    s * n V < ∑ i : Fin (s + 1), G.degree (pl.get (i.castLE (by lia))) := by
  have key := not_of_lt_findIdx hs
  simp_rw [getElem_range, decide_eq_false_iff_not, not_le] at key
  convert key
  rw [Fin.sum_univ_def]
  congr 1
  refine ext_get (by grind [pl.qIndex_lt_length]) fun i hi1 hi2 ↦ ?_
  simp only [get_eq_getElem, getElem_map]
  have hb : i < (List.finRange (s + 1)).length := by simpa using hi1
  have hi2' : i < (l.take (s + 1)).length := by simpa using hi2
  have hXi : ↑((List.finRange (s + 1))[i]'hb) = i := by
    rw [List.getElem_finRange hb, Fin.val_cast]
  have hv : ∀ h : s + 1 ≤ qIndex G l + 1,
      pl.get ((((List.finRange (s + 1))[i]'hb).castLE h)) = (l.take (s + 1))[i]'hi2' := by
    intro h
    simp only [get, Fin.getElem_fin, getElem_take, Fin.val_castLE]
    simp only [hXi]
  rw [hv _]

private lemma pred_mul_lt_sum_degree_get {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} [Nonempty V] (pl : IsPSequence G l) {r : ℕ}
    (hr : r ∈ Set.Icc 1 (qIndex G l)) :
    (r - 1) * n V < ∑ i : Fin r, G.degree (pl.get (i.castLE (by grind))) := by
  rw [Set.mem_Icc] at hr
  convert pl.mul_lt_sum_degree_get (show r - 1 < qIndex G l by lia) <;> lia

/-- Proved by Aristotle -/
private lemma maximalFor_qClass_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} [Nonempty V] (pl : IsPSequence G l) {c : Fin (qIndex G l + 1)}
    :
    MaximalFor (qClass G l · = c) (G.degree ·) (pl.get c) := by
  unfold get
  generalize_proofs bc
  exact ⟨pl.1.qClass_getElem_eq bc (by lia),
    fun v hv _ ↦ (pl.1.maximalFor_take bc).le (adj_take_of_qClass (Fin.val_eq_of_eq hv))⟩

/-- The finset of **c**ommon **n**eighbours of the `𝔓`-sequence's vertices
in the **r**ange `[0,c)`. $\widehat{Γ}([c])$ in the paper. -/
private def cnr {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    [Nonempty V] (pl : IsPSequence G l) (c : Fin (qIndex G l + 1)) : Finset V :=
  {v | ∀ j < c, G.Adj (pl.get j) v}

private lemma cnr_succ_subset_cnr_castSucc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} [Nonempty V] (pl : IsPSequence G l) {i : Fin (qIndex G l)} :
    pl.cnr i.succ ⊆ pl.cnr i.castSucc := fun v mv ↦ by
  simp only [cnr, mem_filter_univ] at mv ⊢
  exact fun j mj ↦ mv j (mj.trans Fin.castSucc_lt_succ)

private lemma card_qClass_eq_cast {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) {i : Fin (qIndex G l)} :
    #{v | qClass G l v = i.castSucc} = #(pl.cnr i.castSucc) - #(pl.cnr i.succ) := by
  classical rw [← card_sdiff_of_subset pl.cnr_succ_subset_cnr_castSucc]
  congr
  ext v
  simp_rw [mem_filter_univ, qClass, Fin.ext_iff, Fin.val_castSucc]
  have meq : min (findIdx (¬G.Adj · v) l) (qIndex G l) = i ↔
      findIdx (¬G.Adj · v) l = i := by grind
  rw [meq, findIdx_eq (by grind [pl.qIndex_lt_length])]
  simp_rw [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    Bool.not_false, decide_eq_true_eq, mem_sdiff, cnr, mem_filter_univ, get]
  conv_rhs =>
    enter [2, 1, j]
    rw [← Fin.le_castSucc_iff, le_iff_lt_or_eq, or_imp]
  rw [forall_and, forall_eq, not_and_or, and_or_left, and_not_self_iff, false_or, and_comm]
  exact Iff.and ⟨fun h j ↦ h j.1, fun h j hj ↦ h ⟨j, by lia⟩ (by simp [Fin.lt_def, hj])⟩
    Iff.rfl

private lemma card_qClass_eq_last {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) : #{v | qClass G l v = Fin.last _} =
    #(pl.cnr (Fin.last _)) := by
  have key : n V = ∑ c, ∑ v with qClass G l v = c, 1 := by
    rw [sum_fiberwise, ← Fintype.card_eq_sum_ones]
  simp_rw [sum_const, smul_eq_mul, mul_one, Fin.sum_univ_castSucc, pl.card_qClass_eq_cast] at key
  have hf (i : Fin (qIndex G l)) : #(pl.cnr i.succ) ≤ #(pl.cnr i.castSucc) :=
    card_le_card pl.cnr_succ_subset_cnr_castSucc
  rw [Fin.sum_univ_sub (fun i ↦ #(pl.cnr i)) hf, show #(pl.cnr 0) = n V by simp [cnr]] at key
  suffices #(pl.cnr (Fin.last (qIndex G l))) ≤ n V by lia
  exact card_le_univ _

private lemma equation_8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) :
    2 * #G.edgeFinset ≤ n V * G.degree (pl.get 0) + ∑ i : Fin (qIndex G l),
      #(pl.cnr i.succ) * (G.degree (pl.get i.succ) - G.degree (pl.get i.castSucc) : ℤ) := by
  let d (c : Fin (qIndex G l + 1)) : ℕ := G.degree (pl.get c)
  change _ ≤ n V * d 0 + ∑ i : Fin (qIndex G l),
    #(pl.cnr i.succ) * (d i.succ - d i.castSucc : ℤ)
  calc
    _ ≤ (∑ c, #{v | qClass G l v = c} * d c : ℤ) := by
      norm_cast
      rw [← _root_.SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← sum_fiberwise _ (qClass G l ·)]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun v cv ↦ ?_
      rw [mem_filter_univ] at cv
      exact pl.maximalFor_qClass_self.le cv
    _ = ∑ i : Fin (qIndex G l), #(pl.cnr i.castSucc) * (d i.castSucc : ℤ) +
        #(pl.cnr (Fin.last (qIndex G l))) * d (Fin.last (qIndex G l)) -
        ∑ i : Fin (qIndex G l), #(pl.cnr i.succ) * (d i.castSucc : ℤ) := by
      have n_anti {i : Fin (qIndex G l)} : #(pl.cnr i.succ) ≤ #(pl.cnr i.castSucc) :=
        card_le_card pl.cnr_succ_subset_cnr_castSucc
      simp_rw [Fin.sum_univ_castSucc, card_qClass_eq_cast pl, card_qClass_eq_last pl,
        Nat.cast_sub n_anti, sub_mul, sum_sub_distrib]
      exact sub_add_eq_add_sub ..
    _ = n V * d 0 + ∑ i : Fin (qIndex G l), #(pl.cnr i.succ) * (d i.succ : ℤ) -
        ∑ i : Fin (qIndex G l), #(pl.cnr i.succ) * (d i.castSucc : ℤ) := by
      rw [← Fin.sum_univ_castSucc fun i ↦ #(pl.cnr i) * (d i : ℤ), Fin.sum_univ_succ]
      simp [cnr]
    _ = _ := by
      rw [add_sub_assoc, ← sum_sub_distrib]
      congr! 2 with i
      rw [mul_sub]

/-- The number of vertices not adjacent to the vertex with index `c` if `c < q`,
and the number of remaining vertices if `c = q`. $k_c$ in the paper. -/
private def adeg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    [Nonempty V] (pl : IsPSequence G l) (c : Fin (qIndex G l + 1)) : ℕ :=
  c.lastCases (n V - ∑ i : Fin (qIndex G l), (n V - G.degree (pl.get i.castSucc)))
    fun i ↦ n V - G.degree (pl.get i.castSucc)

/-- Proved by Aristotle -/
private lemma adeg_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    [Nonempty V] (pl : IsPSequence G l) {c : Fin (qIndex G l + 1)} : 0 < pl.adeg c := by
  unfold adeg
  cases c using Fin.lastCases with
  | cast i => simp [_root_.SimpleGraph.degree_lt_card_verts]
  | last =>
    rw [Fin.lastCases_last, tsub_pos_iff_lt]
    rcases eq_or_ne (qIndex G l) 0 with h | h
    · simp_rw [sum_fin_eq_sum_range, h]
      exact Fintype.card_pos
    · have e :
          ∑ i : Fin (qIndex G l), (n V - G.degree (pl.get i.castSucc)) +
          ∑ i : Fin (qIndex G l), G.degree (pl.get i.castSucc) = qIndex G l * n V := by
        simp_rw [← sum_add_distrib, Nat.sub_add_cancel (G.degree_lt_card_verts _).le, sum_const,
          card_fin, smul_eq_mul]
      conv_rhs at e => rw [← Nat.sub_one_add_one h, add_one_mul]
      suffices (qIndex G l - 1) * n V < ∑ i : Fin (qIndex G l),
        G.degree (pl.get i.castSucc) by lia
      have key := not_of_lt_findIdx (Nat.sub_one_lt h)
      simp_rw [getElem_range, decide_eq_false_iff_not, not_le] at key
      change (qIndex G l - 1) * n V < ((l.take (qIndex G l - 1 + 1)).map (G.degree ·)).sum at key
      rw [Nat.sub_one_add_one h] at key
      convert key
      rw [Fin.sum_univ_def]
      congr 1
      exact ext_get (by simp [pl.qIndex_lt_length.le]) fun _ _ _ ↦ by
        simp [get, finRange]
        congr

/-- Proved by Aristotle -/
private lemma sum_adeg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    [Nonempty V] (pl : IsPSequence G l) : ∑ i, pl.adeg i = n V := by
  simp_rw [Fin.sum_univ_castSucc, adeg, Fin.lastCases_castSucc, Fin.lastCases_last]
  apply Nat.add_sub_of_le
  have := pl.adeg_pos (c := Fin.last _)
  rw [adeg, Fin.lastCases_last, tsub_pos_iff_lt] at this
  exact this.le

private lemma sub_adeg_last_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) :
    n V - pl.adeg (Fin.last _) = ∑ i : Fin (qIndex G l), pl.adeg i.castSucc := by
  rw [← pl.sum_adeg, Fin.sum_univ_castSucc, add_tsub_cancel_right]

/-- Proved by Aristotle -/
private lemma equation_9 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) {i : Fin (qIndex G l)} : n V - ∑ j ≤ i,
    pl.adeg j.castSucc ≤ #(pl.cnr i.succ) := by
  apply Nat.sub_le_of_le_add
  have key : n V ≤ ∑ v, ((if ∀ j ≤ i, G.Adj (pl.get j.castSucc) v then 1 else 0) +
      ∑ j ≤ i, if ¬G.Adj (pl.get j.castSucc) v then 1 else 0) := by
    simp only [Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · lia
    · simp only [not_forall] at h
      rw [zero_add, sum_ite, sum_const_zero, ← card_eq_sum_ones, add_zero, one_le_card]
      obtain ⟨j, hj, jj⟩ := h
      exact ⟨j, mem_filter.mpr ⟨mem_Iic.mpr hj, jj⟩⟩
  simp_rw [ite_not, sum_add_distrib, sum_boole, Nat.cast_id] at key
  refine key.trans (add_le_add (card_le_card fun v hv ↦ ?_) ?_)
  · simp_rw [cnr, mem_filter_univ] at hv ⊢
    exact fun j hj ↦ hv ⟨j.1, by lia⟩ (Nat.le_of_lt_succ hj)
  · classical
    rw [sum_comm]
    exact sum_le_sum fun v _ ↦ by rw [sum_ite, sum_const_zero, zero_add,
      ← card_eq_sum_ones, adeg, Fin.lastCases_castSucc, ← Nat.cast_id (G.degree _),
      G.degree_eq_sum_if_adj, ← card_filter, ← card_compl, compl_filter]

/-- Proved by Aristotle -/
private lemma equation_10 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) :
    G.degree (pl.get (Fin.last _)) ≤ ∑ i : Fin (qIndex G l), pl.adeg i.castSucc := by
  have key := pl.sum_degree_get_le_mul
  simp only [adeg, Fin.sum_univ_castSucc, Fin.lastCases_castSucc] at key ⊢
  have e : ∑ i : Fin (qIndex G l), (n V - G.degree (pl.get i.castSucc)) =
      qIndex G l * n V - ∑ i : Fin (qIndex G l), G.degree (pl.get i.castSucc) := by
    rw [sum_tsub_distrib _ fun _ _ ↦ (G.degree_lt_card_verts _).le, sum_const, card_fin,
      smul_eq_mul, mul_comm]
  lia

private lemma equation_11a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) : 2 * #G.edgeFinset ≤
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      G.degree (pl.get (Fin.last _)) * pl.adeg (Fin.last _) := by
  calc
    _ ≤ _ := pl.equation_8
    _ ≤ n V * G.degree (pl.get 0) +
        ∑ i : Fin (qIndex G l), (n V - ∑ j ≤ i, (pl.adeg j.castSucc : ℤ)) *
          (G.degree (pl.get i.succ) - G.degree (pl.get i.castSucc)) := by
      refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_right ?_ ?_) _
      · have sl : ∑ j ≤ i, pl.adeg j.castSucc ≤ n V := by
          rw [← pl.sum_adeg, Fin.sum_univ_castSucc]
          exact Nat.le_add_right_of_le (sum_le_univ_sum_of_nonneg (by lia))
        rw [← Nat.cast_sum, ← Nat.cast_sub sl, Nat.cast_le]
        exact pl.equation_9
      · rw [sub_nonpos, Nat.cast_le]
        have := pl.1.degree_antitone
        rw [pairwise_iff_get] at this
        exact this _ _ (Nat.lt_succ_self _)
    _ = ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
        G.degree (pl.get (Fin.last _)) * pl.adeg (Fin.last _) := by
      simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← add_sub_assoc]
      rw [← Fin.sum_univ_succ fun i ↦ (n V * G.degree (pl.get i) : ℤ), Fin.sum_univ_castSucc,
        add_sub_cancel_left, sub_sub_eq_add_sub, add_comm, ← pl.sum_adeg, Nat.cast_sum]
      have e₁ (i : Fin (qIndex G l)) :=
        sum_map (Iic i) Fin.castSuccEmb fun j ↦ (pl.adeg j : ℤ)
      simp_rw [Fin.map_castSuccEmb_Iic, Fin.coe_castSuccEmb] at e₁
      simp_rw [← e₁]
      have s : Iic (Fin.last (qIndex G l)) = univ := by simp [eq_univ_iff_forall, Fin.le_last]
      rw [← s, ← Fin.sum_univ_castSucc fun i ↦
        (∑ x ∈ Iic i, (pl.adeg x : ℤ)) * G.degree (pl.get i),
        Fin.sum_univ_succ, add_sub_assoc, ← sum_sub_distrib]
      simp_rw [← sub_mul]
      have s₁ (i : Fin (qIndex G l)) : Iic i.castSucc ⊆ Iic i.succ := by
        rw [Iic_subset_Iic]
        exact Fin.castSucc_le_succ _
      have e₃ (i : Fin (qIndex G l)) : Iic i.succ \ Iic i.castSucc = {i.succ} := by
        ext j
        simp_rw [mem_sdiff, mem_Iic, not_le, Finset.mem_singleton, Fin.castSucc_lt_iff_succ_le,
          le_antisymm_iff]
      conv_lhs =>
        enter [2, 2, i]
        rw [← sum_sdiff (s₁ i), e₃, Finset.sum_singleton, add_sub_cancel_right]
      rw [show Iic (0 : Fin (qIndex G l + 1)) = {0} by ext; simp, Finset.sum_singleton,
        ← Fin.sum_univ_succ fun i ↦ (pl.adeg i : ℤ) * G.degree (pl.get i),
        Fin.sum_univ_castSucc,
        mul_comm]

/-- We break the proof of equation 11 here so we can later substitute a strict version
to prove the lower bound on the degree sum. -/
private lemma equation_11b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) :
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      G.degree (pl.get (Fin.last _)) * pl.adeg (Fin.last _) ≤
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      (∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ)) * pl.adeg (Fin.last _) := by
  gcongr
  rw [← Nat.cast_sum, Nat.cast_le]
  exact pl.equation_10

private lemma equation_11c {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) :
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      (∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ)) * pl.adeg (Fin.last _) =
    ∑ i, ∑ j with i ≠ j, (pl.adeg i * pl.adeg j : ℤ) := by
  have {i : Fin (qIndex G l)} :
      (n V - pl.adeg i.castSucc : ℤ) = G.degree (pl.get i.castSucc) := by
    rw [adeg, Fin.lastCases_castSucc, Nat.cast_sub (G.degree_lt_card_verts _).le, sub_sub_cancel]
  simp_rw [← this, mul_sub, ← sq, sum_sub_distrib]
  have e : (∑ i : Fin (qIndex G l), pl.adeg i.castSucc : ℤ) = n V - pl.adeg (Fin.last _) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_sum, ← Nat.cast_add, ← pl.sum_adeg,
      Fin.sum_univ_castSucc]
  rw [e, sub_mul, ← sq, sub_add_sub_comm,
    ← Fin.sum_univ_castSucc fun i ↦ (pl.adeg i ^ 2 : ℤ),
    ← sum_mul, mul_comm, ← mul_add, ← Fin.sum_univ_castSucc fun i ↦ (pl.adeg i : ℤ),
    sub_eq_iff_eq_add]
  have e₂ : ∑ i, (pl.adeg i ^ 2 : ℤ) =
      ∑ i, ∑ j with i = j, (pl.adeg i * pl.adeg j : ℤ) := by
    simp only [sum_filter, sum_ite_eq, mem_univ, ↓reduceIte, sq]
  rw [e₂, add_comm (Finset.sum ..), ← sum_add_distrib]
  simp_rw [sum_filter_add_sum_filter_not, ← pl.sum_adeg, Nat.cast_sum, sum_mul, mul_sum]

private theorem equation_11 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} [Nonempty V] (pl : IsPSequence G l) : 2 * #G.edgeFinset ≤ ∑ i, ∑ j with i ≠
    j, pl.adeg i * pl.adeg j :=
  mod_cast pl.equation_11a |>.trans pl.equation_11b |>.trans_eq pl.equation_11c

end IsPSequence

end

section TuranNumber

/-- Proved by Aristotle -/
private lemma pair_sum_mul_le_turanNumber {n : ℕ} {f : Fin n → ℕ} :
    ∑ i, ∑ j with i ≠ j, f i * f j ≤ 2 * turanNumber (∑ i, f i) n := by
  let H : SimpleGraph (Σ i, Fin (f i)) := ⟨fun x y ↦ x.1 ≠ y.1, by tauto, by tauto⟩
  have cfH : H.CliqueFree (n + 1) := fun s ⟨hs₁, hs₂⟩ ↦ by
    have c := (s.image (·.1)).card_le_univ
    rw [Fintype.card_fin] at c
    apply absurd c
    have ic : (SetLike.coe s).InjOn (·.1) := fun v mv w mw e ↦ not_imp_not.mp (hs₁ mv mw) e
    rw [not_le, card_image_of_injOn ic]
    lia
  replace cfH := cfH.card_edgeFinset_le
  rw [show Fintype.card (Σ i, Fin (f i)) = ∑ i, f i by simp] at cfH
  have eH : ∑ i, ∑ j with i ≠ j, f i * f j = 2 * #H.edgeFinset := by
    have hdeg : ∀ x, H.degree x = ∑ y, if H.Adj x y then 1 else 0 :=
      fun x ↦ by exact_mod_cast H.degree_eq_sum_if_adj x
    simp_rw [← _root_.SimpleGraph.sum_degrees_eq_twice_card_edges, hdeg,
      Fintype.sum_sigma, H]
    have rsum (c₁ c₂ : Fin n) :
        (∑ x : Fin (f c₁), ∑ y : Fin (f c₂), if c₁ ≠ c₂ then 1 else 0) =
        if c₁ ≠ c₂ then f c₁ * f c₂ else 0 := by simp
    conv_rhs =>
      enter [2, c₁]
      rw [sum_comm]
      enter [2, c₂]
      rw [rsum]
    simp_rw [sum_filter]
  rwa [eH, mul_le_mul_iff_right₀ zero_lt_two]

end TuranNumber

private lemma nonempty_of_params {V : Type*} [Fintype V] {r : ℕ} (hr : r ∈ Set.Icc 1 (n V)) :
    Nonempty V := by
  rw [← Fintype.card_pos_iff]
  grind

namespace IsPSequence

private theorem equation_12 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V))
    (hm : turanNumber (n V) r ≤ #G.edgeFinset) : r ≤ qIndex G l + 1 := by
  let _ := nonempty_of_params hr
  rw [← mul_le_mul_iff_right₀ zero_lt_two] at hm
  have key := hm.trans (pl.equation_11.trans pair_sum_mul_le_turanNumber)
  have bq : qIndex G l + 1 ∈ Set.Icc 1 (n V) :=
    ⟨by lia, pl.qIndex_lt_length.trans_le pl.1.nodup.length_le_card⟩
  rwa [pl.sum_adeg, mul_le_mul_iff_right₀ zero_lt_two,
    _root_.SimpleGraph.strictMonoOn_turanNumber.le_iff_le hr bq] at key

private lemma equation_10_strict {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {r : ℕ} (pl : IsPSequence G l) (_hr : r ∈ Set.Icc 1 (n V)) [Nonempty V] :
    ∑ i, G.degree (pl.get i) < qIndex G l * n V →
    G.degree (pl.get (Fin.last _)) < ∑ i : Fin (qIndex G l), pl.adeg i.castSucc := by
  simp only [IsPSequence.adeg, Fin.sum_univ_castSucc, Fin.lastCases_castSucc]
  have e : ∑ i : Fin (qIndex G l), (n V - G.degree (pl.get i.castSucc)) =
      qIndex G l * n V - ∑ i : Fin (qIndex G l), G.degree (pl.get i.castSucc) := by
    rw [sum_tsub_distrib _ fun _ _ ↦ (G.degree_lt_card_verts _).le, sum_const, card_fin,
      smul_eq_mul, mul_comm]
  lia

private lemma equation_11b_strict {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V)) [Nonempty V] :
    ∑ i, G.degree (pl.get i) < qIndex G l * n V →
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      G.degree (pl.get (Fin.last _)) * pl.adeg (Fin.last _) <
    ∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ) * G.degree (pl.get i.castSucc) +
      (∑ i : Fin (qIndex G l), (pl.adeg i.castSucc : ℤ)) * pl.adeg (Fin.last _) := by
  intro h
  gcongr <;> norm_cast
  · exact pl.adeg_pos
  · exact pl.equation_10_strict hr h

private lemma equation_11_strict {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V)) [Nonempty V] :
    ∑ i, G.degree (pl.get i) < qIndex G l * n V →
    2 * #G.edgeFinset < ∑ i, ∑ j with i ≠ j, pl.adeg i * pl.adeg j := by
  intro h
  exact_mod_cast pl.equation_11a |>.trans_lt (pl.equation_11b_strict hr h)
    |>.trans_eq pl.equation_11c

private theorem equation_12_strict {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V))
    (hm : turanNumber (n V) r ≤ #G.edgeFinset) [Nonempty V] :
    ∑ i, G.degree (pl.get i) < qIndex G l * n V → r ≤ qIndex G l := by
  intro h
  rw [← mul_le_mul_iff_right₀ zero_lt_two] at hm
  have key := hm.trans_lt ((pl.equation_11_strict hr h).trans_le pair_sum_mul_le_turanNumber)
  have bq : qIndex G l + 1 ∈ Set.Icc 1 (n V) :=
    ⟨by lia, pl.qIndex_lt_length.trans_le pl.1.nodup.length_le_card⟩
  rwa [pl.sum_adeg, mul_lt_mul_iff_right₀ zero_lt_two,
    _root_.SimpleGraph.strictMonoOn_turanNumber.lt_iff_lt hr bq, Nat.lt_add_one_iff] at key

private theorem sum_degree_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V))
    (hm : turanNumber (n V) r ≤ #G.edgeFinset) [Nonempty V] :
    (r - 1) * n V ≤ ∑ i : Fin r, G.degree (pl.get (i.castLE (pl.equation_12 hr hm))) := by
  generalize_proofs e12
  by_contra! h
  obtain rfl | hrq := e12.eq_or_lt
  · simp_rw [add_tsub_cancel_right, Fin.castLE_refl] at h
    grind [pl.equation_12_strict hr hm h]
  · exact lt_asymm h (pl.pred_mul_lt_sum_degree_get ⟨hr.1, by lia⟩)

private theorem mul_length_sub_one_le_sum_take {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V} {r : ℕ} (pl : IsPSequence G l) (hr : r ∈ Set.Icc 1 (n V))
    (hm : turanNumber (n V) r ≤ #G.edgeFinset) :
    let l' := l.take r
    n V * (l'.length - 1) ≤ ∑ c : Fin l'.length, G.degree l'[c] := by
  extract_lets l'
  let _ := nonempty_of_params hr
  have len_take : l'.length = r :=
    length_take_of_le (by grind [pl.equation_12 hr hm, pl.qIndex_lt_length])
  simp_rw [len_take, mul_comm (n V)]
  convert pl.sum_degree_lower_bound hr hm using 1
  simp_rw [Fin.sum_univ_def]
  congr 1
  refine ext_get (by simp [len_take]) fun i _ _ ↦ ?_
  simp only [Fin.getElem_fin, get_eq_getElem, getElem_map]
  congr!
  simp only [getElem_finRange, Fin.cast_mk, get, Fin.castLE_mk, Fin.getElem_fin]
  exact getElem_take

end IsPSequence

/-- Proved by Aristotle -/
private theorem exists_isPSequence {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    : ∃ l, IsPSequence G l := by
  classical
  have fgc : {l | IsGreedyClique G l}.Finite := by
    refine (finite_length_le V (n V)).subset fun l gc ↦ ?_
    have := card_le_univ l.toFinset
    rwa [toFinset_card_of_nodup gc.nodup] at this
  obtain ⟨l, gc, maxl⟩ := fgc.exists_maximalFor length _ ⟨_, .nil⟩
  refine ⟨l, gc, fun v ↦ ?_⟩
  contrapose! maxl
  obtain ⟨u, hu⟩ := {u | ∀ w ∈ l, G.Adj w u}.toFinite.exists_maximalFor
    (G.degree ·) _ ⟨_, maxl⟩
  exact ⟨_, gc.append_singleton _ _ hu, by simp⟩

/-- Erdős Problem 904. -/
private theorem erdos904 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : r ∈ Set.Icc 1 (n V)) (hm : turanNumber (n V) r ≤ #G.edgeFinset) : ∃ s, G.IsNClique r
    s ∧ 2 * r * #G.edgeFinset ≤ n V * ∑ v ∈ s, G.degree v := by
  let _ := nonempty_of_params hr
  obtain ⟨l, pl⟩ : ∃ l, IsPSequence G l := exists_isPSequence
  have key := pl.1.take.equation_16 (pl.mul_length_sub_one_le_sum_take hr hm)
  have nodup_take : (l.take r).Nodup := pl.1.take.nodup
  have len_take : (l.take r).length = r :=
    length_take_of_le (by grind [pl.equation_12 hr hm, pl.qIndex_lt_length])
  classical
  refine ⟨(l.take r).toFinset, ?_, ?_⟩
  · constructor
    · rw [_root_.SimpleGraph.IsClique,
        @pairwise_iff_coe_toFinset_pairwise _ _ _ _ G.symm nodup_take]
      exact pl.1.pairwise_adj.take
    · rwa [toFinset_card_of_nodup nodup_take]
  · nth_rw 1 [len_take, mul_right_comm, Fin.sum_univ_def] at key
    rw [sum_toFinset _ nodup_take]
    convert key
    refine ext_get (by simp) fun i _ _ ↦ ?_
    simp only [get_eq_getElem, map_take, getElem_take, getElem_map, Fin.getElem_fin]
    grind

end SimpleGraph

/--
Resolved true: Bollobas-Nikiforov (EJC 12 (2005) N21) abstract: for every r>=2, if m>=t_r(n)
then some r-clique has degree sum >= 2rm/n. Lean uses Mathlib turanGraph n r (r parts, so
t_r(n)) and r in [2,n] (r>n is forced out since T(n,r)=K_n has no r-clique). The pinned plby
Lean file proves erdos904 for r in [1,n], which implies the local target. Polarity holds; data
targets n and turanNumber move as definitions. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: B. Bollobas and V. Nikiforov, The
Sum of Degrees in Cliques, Electron. J. Combin. 12 (2005) N21, https://doi.org/10.37236/1988;
plby/lean-proofs Erdos904.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos904.lean;
Erdos Problems #904, https://www.erdosproblems.com/904. Moved from
`OpenConjectures/Combinatorics/ErdosProblem904`.
-/
public theorem conjecture_holds : conjecture := by
  intro V _ G _ r hr hm
  obtain ⟨hr1, hr2⟩ := Set.mem_Icc.mp hr
  exact SimpleGraph.erdos904 (Set.mem_Icc.mpr ⟨by lia, hr2⟩) hm

end MathlibExt.Combinatorics.ErdosProblem904Wanted
