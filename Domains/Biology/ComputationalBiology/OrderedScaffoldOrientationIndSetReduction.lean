/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
public import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# INDEPENDENT-SET reduces to the OOS problem on a linear genome

A map `reduceOOS` on bit strings sending an INDEPENDENT-SET instance `(k, G)`, with `G` a graph on
`n` vertices given by its pair bits (`Cslib.Complexity.Karp.encodeKG`), to an instance of the
orientation of ordered scaffolds problem on the linear genome `linearGenome n` (`oosLinearDec`),
and the correctness of this map: `indSetDec x = oosLinearDec (reduceOOS x)` for every bit string
`x` (`indSetDec_eq_oosLinearDec_reduceOOS`).

The scaffold `0` is an extra variable `z` and the scaffold `v + 1` stands for the vertex `v`. On
the linear genome every non-conflicting realization comes from strands `σ`, and a point with
known orientations `(a, b)` on the scaffolds `(x, y)` is consistent exactly when `σ x = a` and
`σ y = b` (`isNonConflictingRealization_linear_iff`, `oosValue_linear`). The instance has:

* for every vertex `v`, the point `(→0, →(v + 1))` of weight `1`;
* for every edge `{i, j}` with `i < j`, the three points `(←(i + 1), ←(j + 1))`,
  `(→(i + 1), ←(j + 1))` and `(←(i + 1), →(j + 1))`, each of weight `n + 1`;
* the bound `K = k + (n + 1) m`, where `m` is the number of edges.

Exactly one of the three points of an edge is consistent unless both of its vertices are
selected, and the vertex points contribute at most `n < n + 1`. So some strands reach `K` exactly
when the selected vertices form an independent set of at least `k` vertices with `σ 0` true, that
is, when `G` has an independent set of exactly `k` vertices.

Undecodable input, and input whose number of pair bits is wrong, goes to the empty string, which
does not decode as an OOS instance.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.IndSetReduction

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding Finset

/-! ### The map -/

/-- **Edges of an encoded graph.** For a number of vertices `n` and pair bits `bits`, the pairs
`(i, j)` with `i < j < n`, in encoding order, whose pair bit is true. -/
def edges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (pairs n).filter fun e => adjBits n bits e.1 e.2

/-- **Codes of the linear genome.** The encoded unoriented points `(i, i + 1)` for `i < n`. -/
def genomeCodes (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).map fun i => (i, i + 1, 0, 0)

/-- **Codes of the vertex points.** For every vertex `v < n`, the encoded point `(→0, →(v + 1))`
with weight `1`. -/
def vertexCodes (n : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  (List.range n).map fun v => ((0, v + 1, 1, 1), 1)

/-- **Codes of the points of an edge.** For an edge `(i, j)`, the encoded points
`(←(i + 1), ←(j + 1))`, `(→(i + 1), ←(j + 1))` and `(←(i + 1), →(j + 1))`, each with weight
`n + 1`. -/
def edgeCodes (n : ℕ) (e : ℕ × ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  [((e.1 + 1, e.2 + 1, 2, 2), n + 1), ((e.1 + 1, e.2 + 1, 1, 2), n + 1),
    ((e.1 + 1, e.2 + 1, 2, 1), n + 1)]

/-- **The OOS instance of an INDEPENDENT-SET instance.** The linear genome on the scaffolds
`0, …, n`, the points of the edges in encoding order followed by the vertex points, and the bound
`k + (n + 1) m`, where `m` is the number of edges. -/
def oosOf (k n : ℕ) (bits : List Bool) : OOSInstance :=
  (genomeCodes n, (edges n bits).flatMap (edgeCodes n) ++ vertexCodes n,
    k + (n + 1) * (edges n bits).length)

/-- **The reduction on bit strings.** A bit string `1^k 0 1^n 0 b` whose list `b` has one bit per
pair `i < j < n` goes to the canonical encoding of `oosOf k n b`; every other bit string goes to
the empty string. -/
def reduceOOS (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length then bitEncode (oosOf k n bits) else []
  | none => []

/-! ### Decoding the instance -/

/-- A code `c` of an orientation admits the strand `b`: it is `0` (unknown), or `1` (original)
with `b` true, or `2` (reverse) with `b` false. -/
def LitOK (c : ℕ) (b : Bool) : Prop := c = 0 ∨ (c = 1 ∧ b = true) ∨ (c = 2 ∧ b = false)

instance (c : ℕ) (b : Bool) : Decidable (LitOK c b) := by
  unfold LitOK
  infer_instance

theorem decodeOrientation_eq_some {c : ℕ} {a : Option Bool} :
    decodeOrientation c = some a ↔
      (c = 0 ∧ a = none) ∨ (c = 1 ∧ a = some true) ∨ (c = 2 ∧ a = some false) := by
  rcases c with _ | _ | _ | c <;> simp [decodeOrientation, eq_comm]

/-- A decoded point has the scaffolds of its code, and its realizations are the pairs of strands
admitted by its two orientation codes. -/
theorem decodePoint_spec {y : ℕ × ℕ × ℕ × ℕ} {p : AssemblyPoint ℕ}
    (h : decodePoint y = some p) (u v : Bool) :
    p.fst = y.1 ∧ p.snd = y.2.1 ∧
      ((u, v) ∈ realizations p ↔ LitOK y.2.2.1 u ∧ LitOK y.2.2.2 v) := by
  unfold decodePoint at h
  by_cases hlt : y.1 < y.2.1
  swap
  · rw [dite_eq_right hlt] at h
    cases h
  rw [dite_eq_left hlt] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, rfl, ?_⟩
  rw [decodeOrientation_eq_some] at ha hb
  simp only [realizations, Finset.mem_filter, Finset.mem_univ, true_and, LitOK]
  rcases ha with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases hb with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    cases u <;> cases v <;> simp [h1, h2]

/-- Codes with increasing scaffolds and orientation codes at most `2` decode. -/
theorem decodePoint_isSome {y : ℕ × ℕ × ℕ × ℕ} (h : y.1 < y.2.1) (ha : y.2.2.1 ≤ 2)
    (hb : y.2.2.2 ≤ 2) : (decodePoint y).isSome := by
  obtain ⟨i, j, a, b⟩ := y
  simp only at h ha hb
  unfold decodePoint
  rw [dite_eq_left h]
  interval_cases a <;> interval_cases b <;> simp [decodeOrientation]

theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      filterMap_eq_map_of fun a' ha' => h a' (List.mem_cons_of_mem a ha')]

theorem mapM_eq_some_filterMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → l.mapM f = some (l.filterMap f)
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    have ih := mapM_eq_some_filterMap f l fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    simp [List.mapM_cons, hb, ih]

theorem genomeCodes_filterMap (n : ℕ) :
    (genomeCodes n).filterMap decodePoint = List.ofFn (linearGenome n) := by
  rw [genomeCodes, List.filterMap_map, filterMap_eq_map_of
    (g := fun i => (⟨i, i + 1, none, none, Nat.lt_succ_self i⟩ : AssemblyPoint ℕ))
    (fun i _ => by simp [decodePoint, decodeOrientation])]
  apply List.ext_getElem <;> simp [linearGenome]

/-- Every code of the instance has increasing scaffolds at most `n`, orientation codes `1` or
`2`, and a positive weight. -/
theorem mem_osCodes {k n : ℕ} {bits : List Bool} {y : (ℕ × ℕ × ℕ × ℕ) × ℕ}
    (hy : y ∈ (oosOf k n bits).2.1) :
    y.1.1 < y.1.2.1 ∧ y.1.2.1 ≤ n ∧ 1 ≤ y.1.2.2.1 ∧ y.1.2.2.1 ≤ 2 ∧ 1 ≤ y.1.2.2.2 ∧
      y.1.2.2.2 ≤ 2 ∧ 0 < y.2 := by
  simp only [oosOf, List.mem_append, List.mem_flatMap] at hy
  rcases hy with ⟨e, he, hy⟩ | hy
  · simp only [edges, List.mem_filter] at he
    obtain ⟨i, j⟩ := e
    rw [mem_pairs] at he
    simp only [edgeCodes, List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> dsimp only <;> omega
  · simp only [vertexCodes, List.mem_map, List.mem_range] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    dsimp only
    omega

/-- The decoded points of the instance, paired with their weights. -/
def decodeOs (l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : List (AssemblyPoint ℕ × ℕ) :=
  l.filterMap fun y => (decodePoint y.1).map fun p => (p, y.2)

theorem decodeInstance_oosOf (k n : ℕ) (bits : List Bool) :
    decodeInstance (oosOf k n bits) =
      some (List.ofFn (linearGenome n), decodeOs (oosOf k n bits).2.1, (oosOf k n bits).2.2) := by
  have h1 : (genomeCodes n).mapM decodePoint = some (List.ofFn (linearGenome n)) := by
    rw [mapM_eq_some_filterMap, genomeCodes_filterMap]
    intro y hy
    simp only [genomeCodes, List.mem_map, List.mem_range] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact decodePoint_isSome (Nat.lt_succ_self i) (by simp) (by simp)
  have h2 : (oosOf k n bits).2.1.mapM (fun y => (decodePoint y.1).map fun p => (p, y.2)) =
      some (decodeOs (oosOf k n bits).2.1) := by
    rw [mapM_eq_some_filterMap]
    · rfl
    · intro y hy
      obtain ⟨h1, -, -, h2, -, h3, -⟩ := mem_osCodes hy
      simpa using decodePoint_isSome h1 h2 h3
  unfold decodeInstance
  rw [show (oosOf k n bits).1 = genomeCodes n from rfl, h1, h2]
  rfl

/-! ### The objective as a sum over codes -/

/-- **Value of a code under strands.** The weight of the code when both of its orientation codes
admit the strands of its scaffolds, and `0` otherwise. -/
def codeVal (σ : ℕ → Bool) (y : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  if LitOK y.1.2.2.1 (σ y.1.1) ∧ LitOK y.1.2.2.2 (σ y.1.2.1) then y.2 else 0

/-- For codes with increasing scaffolds and orientation codes at most `2` (the codes that decode),
the objective of strands on the decoded points is the sum of the code values. -/
theorem sum_decodeOs (σ : ℕ → Bool) {l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)}
    (hl : ∀ y ∈ l, y.1.1 < y.1.2.1 ∧ y.1.2.2.1 ≤ 2 ∧ y.1.2.2.2 ≤ 2) :
    ((decodeOs l).map fun o =>
        if (σ o.1.fst, σ o.1.snd) ∈ realizations o.1 then (o.2 : ℝ) else 0).sum =
      ((l.map (codeVal σ)).sum : ℕ) := by
  induction l with
  | nil => simp [decodeOs]
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := hl y List.mem_cons_self
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (decodePoint_isSome h1 h2 h3)
    have ih' := ih fun y' hy' => hl y' (List.mem_cons_of_mem y hy')
    obtain ⟨hf, hs, hr⟩ := decodePoint_spec hp (σ y.1.1) (σ y.1.2.1)
    simp only [decodeOs, List.filterMap_cons, hp, Option.map_some, List.map_cons,
      List.sum_cons] at ih' ⊢
    rw [ih', Nat.cast_add, hf, hs]
    congr 1
    unfold codeVal
    by_cases hc : LitOK y.1.2.2.1 (σ y.1.1) ∧ LitOK y.1.2.2.2 (σ y.1.2.1)
    · rw [ite_eq_left (hr.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hr.1 h)), ite_eq_right hc]
      simp

/-- An edge contributes `n + 1` unless both of its vertices have true strands. -/
theorem sum_edgeCodes (σ : ℕ → Bool) (n : ℕ) (e : ℕ × ℕ) :
    ((edgeCodes n e).map (codeVal σ)).sum =
      if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then 0 else n + 1 := by
  cases h1 : σ (e.1 + 1) <;> cases h2 : σ (e.2 + 1) <;>
    simp [edgeCodes, codeVal, LitOK, h1, h2]

theorem sum_vertexCodes (σ : ℕ → Bool) (n : ℕ) :
    ((vertexCodes n).map (codeVal σ)).sum =
      (univ.filter fun v : Fin n => σ 0 = true ∧ σ (v + 1) = true).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [vertexCodes]
  | succ n ih =>
    simp only [vertexCodes, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    rw [ih, Fin.sum_univ_castSucc]
    simp [codeVal, LitOK]

theorem sum_flatMap_nat {α β : Type} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_map_const_nat {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = c * l.length := by
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-! ### Edges and the graph -/

theorem mem_edges {n : ℕ} {bits : List Bool} {i j : ℕ} :
    (i, j) ∈ edges n bits ↔ i < j ∧ j < n ∧ adjBits n bits i j = true := by
  simp [edges, mem_pairs, and_assoc]

theorem adj_of_mem_edges {n : ℕ} {bits : List Bool} {i j : ℕ} (h : (i, j) ∈ edges n bits) :
    ∃ (hi : i < n) (hj : j < n), (toGraph n bits).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  obtain ⟨hij, hj, ha⟩ := mem_edges.1 h
  exact ⟨hij.trans hj, hj, fun he => by simp at he; omega, ha⟩

theorem mem_edges_of_adj {n : ℕ} {bits : List Bool} {u v : Fin n}
    (h : (toGraph n bits).Adj u v) (huv : (u : ℕ) < v) : ((u : ℕ), (v : ℕ)) ∈ edges n bits :=
  mem_edges.2 ⟨huv, v.2, h.2⟩

/-! ### Correctness -/

/-- **The objective of strands.** The total value of the codes of the instance under strands `σ`:
`n + 1` for every edge whose two vertices do not both have true strands, plus the number of
vertices `v` with `σ 0` and `σ (v + 1)` true. -/
theorem sum_osCodes (σ : ℕ → Bool) (k n : ℕ) (bits : List Bool) :
    (((oosOf k n bits).2.1).map (codeVal σ)).sum =
      ((edges n bits).map fun e =>
          if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then 0 else n + 1).sum +
        (univ.filter fun v : Fin n => σ 0 = true ∧ σ (v + 1) = true).card := by
  simp only [oosOf, List.map_append, List.sum_append, sum_flatMap_nat, sum_edgeCodes,
    sum_vertexCodes]

theorem card_filter_le_fin (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card ≤ n := by
  simpa using Finset.card_filter_le (univ : Finset (Fin n)) p

/-- **Reaching the bound means an independent set.** If strands reach `k + (n + 1) m`, the graph
has an independent set of exactly `k` vertices. -/
theorem exists_indepSet_of_le {k n : ℕ} {bits : List Bool} (σ : ℕ → Bool)
    (h : k + (n + 1) * (edges n bits).length ≤ (((oosOf k n bits).2.1).map (codeVal σ)).sum) :
    ∃ s, (toGraph n bits).IsNIndepSet k s := by
  rw [sum_osCodes] at h
  set E := edges n bits
  have hbad : ∀ e ∈ E, ¬(σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true) := by
    intro e he hboth
    have hsplit : (E.map fun e => if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then 0 else n + 1).sum
        + (E.map fun e => if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then n + 1 else 0).sum
        = (n + 1) * E.length := by
      rw [← List.sum_map_add, ← sum_map_const_nat]
      congr 1
      apply List.map_congr_left
      intro e' _
      split_ifs <;> simp
    have hge : n + 1 ≤ (E.map fun e => if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then n + 1
        else 0).sum := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : ℕ × ℕ =>
        if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then n + 1 else 0) he)
      simpa [hboth] using this
    have hv := card_filter_le_fin n fun v : Fin n => σ 0 = true ∧ σ (v + 1) = true
    generalize (n + 1) * E.length = T at *
    omega
  set S := univ.filter fun v : Fin n => σ 0 = true ∧ σ (v + 1) = true with hS
  have hsum : (E.map fun e => if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then 0 else n + 1).sum
      = (n + 1) * E.length := by
    rw [← sum_map_const_nat]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [ite_eq_right (hbad e he)]
  have hk : k ≤ S.card := by
    rw [hsum] at h
    generalize (n + 1) * E.length = T at h
    omega
  obtain ⟨t, hts, htk⟩ := Finset.exists_subset_card_eq hk
  refine ⟨t, ⟨fun u hu v hv huv hadj => ?_, htk⟩⟩
  have hu' := (Finset.mem_filter.1 (hts hu)).2
  have hv' := (Finset.mem_filter.1 (hts hv)).2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
  · exact hbad _ (mem_edges_of_adj hadj hlt) ⟨hu'.2, hv'.2⟩
  · exact hbad _ (mem_edges_of_adj hadj.symm hgt) ⟨hv'.2, hu'.2⟩

/-- **An independent set reaches the bound.** If the graph has an independent set of exactly `k`
vertices, some strands reach `k + (n + 1) m`. -/
theorem le_of_indepSet {k n : ℕ} {bits : List Bool} {s : Finset (Fin n)}
    (hs : (toGraph n bits).IsNIndepSet k s) :
    ∃ σ : ℕ → Bool,
      k + (n + 1) * (edges n bits).length ≤ (((oosOf k n bits).2.1).map (codeVal σ)).sum := by
  classical
  let σ : ℕ → Bool := fun x => decide (x = 0 ∨ ∃ v ∈ s, (v : ℕ) + 1 = x)
  have hσv : ∀ v : Fin n, σ (v + 1) = true ↔ v ∈ s := by
    intro v
    simp only [σ, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨w, hw, he⟩)
      · omega
      · rwa [show w = v from Fin.ext (by omega)] at hw
    · intro hv
      exact Or.inr ⟨v, hv, rfl⟩
  have hσ0 : σ 0 = true := by simp [σ]
  refine ⟨σ, ?_⟩
  rw [sum_osCodes]
  have hE : ((edges n bits).map fun e =>
      if σ (e.1 + 1) = true ∧ σ (e.2 + 1) = true then 0 else n + 1).sum =
        (n + 1) * (edges n bits).length := by
    rw [← sum_map_const_nat]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, hadj⟩ := adj_of_mem_edges he
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have hi' := (hσv ⟨i, hi⟩).1 h1
    have hj' := (hσv ⟨j, hj⟩).1 h2
    exact hs.1 hi' hj' hadj.ne hadj
  have hV : (univ.filter fun v : Fin n => σ 0 = true ∧ σ (v + 1) = true) = s := by
    ext v
    simp [hσ0, hσv]
  rw [hE, hV, hs.2, Nat.add_comm]

/-! ### The decision problems -/

theorem bitDecode_nil : bitDecode (α := OOSInstance) [] = none := rfl

theorem oosLinearDec_nil : oosLinearDec [] = false := by
  simp [oosLinearDec, oosDecWith, bitDecode_nil]

theorem get_ofFn_linearGenome (n : ℕ) :
    (List.ofFn (linearGenome n)).get = linearGenome n ∘ Fin.cast (List.length_ofFn) := by
  funext i
  simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem scaffolds_cast {n n' : ℕ} (h : n' = n) (A : Fin n → AssemblyPoint ℕ) :
    scaffolds (A ∘ Fin.cast h) = scaffolds A := by
  subst h
  rfl

theorem exists_value_cast {n n' : ℕ} (h : n' = n) (A : Fin n → AssemblyPoint ℕ) {m : ℕ}
    (O : Fin m → AssemblyPoint ℕ) (w : Fin m → ℝ) (K : ℝ) :
    (∃ q : Fin n' → Bool × Bool, IsNonConflictingRealization (A ∘ Fin.cast h) q ∧
        K ≤ oosValue (A ∘ Fin.cast h) O w q) ↔
      ∃ q, IsNonConflictingRealization A q ∧ K ≤ oosValue A O w q := by
  subst h
  rfl

theorem mem_scaffolds_linearGenome {n s : ℕ} (hs : s ≤ n) (hn : 0 < n) :
    s ∈ scaffolds (linearGenome n) := by
  simp only [scaffolds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact Or.inl ⟨⟨s, hlt⟩, rfl⟩
  · exact Or.inr ⟨⟨s - 1, by omega⟩, by simp [linearGenome]; omega⟩

/-- **The OOS side of the reduction.** The OOS problem on the linear genome accepts the encoding
of `oosOf k n bits` exactly when the graph `toGraph n bits` has an independent set of exactly `k`
vertices. -/
theorem oosLinearDec_bitEncode_oosOf (k n : ℕ) (bits : List Bool) :
    oosLinearDec (bitEncode (oosOf k n bits)) = true ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  classical
  have hcodes := fun y (hy : y ∈ (oosOf k n bits).2.1) => mem_osCodes hy
  simp only [oosLinearDec, oosDecWith, bitDecode_bitEncode, decodeInstance_oosOf,
    decide_eq_true_eq]
  unfold OOSAccepts
  set Os := decodeOs (oosOf k n bits).2.1 with hOs
  have hOsmem : ∀ o ∈ Os, o.1.fst ∈ scaffolds (linearGenome n) ∧
      o.1.snd ∈ scaffolds (linearGenome n) ∧ 0 < o.2 ∧ o.1.snd ≤ n := by
    intro o ho
    simp only [hOs, decodeOs, List.mem_filterMap] at ho
    obtain ⟨y, hy, hyo⟩ := ho
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hyo
    obtain ⟨h1, h2, -, -, -, -, h3⟩ := hcodes y hy
    obtain ⟨hf, hs, -⟩ := decodePoint_spec hp true true
    dsimp only
    refine ⟨?_, ?_, h3, by omega⟩
    · rw [hf]; exact mem_scaffolds_linearGenome (by omega) (by omega)
    · rw [hs]; exact mem_scaffolds_linearGenome h2 (by omega)
  have hsum : ∀ σ : ℕ → Bool,
      (∑ l : Fin Os.length, if (σ (Os.get l).1.fst, σ (Os.get l).1.snd) ∈
          realizations (Os.get l).1 then ((Os.get l).2 : ℝ) else 0) =
        ((((oosOf k n bits).2.1).map (codeVal σ)).sum : ℕ) := by
    intro σ
    rw [← sum_decodeOs σ fun y hy => ?_]
    · simp only [List.get_eq_getElem]
      exact Fin.sum_univ_fun_getElem Os fun o =>
        if (σ o.1.fst, σ o.1.snd) ∈ realizations o.1 then (o.2 : ℝ) else 0
    · obtain ⟨h1, -, -, h2, -, h3, -⟩ := hcodes y hy
      exact ⟨h1, h2, h3⟩
  constructor
  · rintro ⟨-, -, -, q, hq, hK⟩
    simp only [get_ofFn_linearGenome] at hq hK
    obtain ⟨q', hq', hK'⟩ := (exists_value_cast _ (linearGenome n) _ _ _).1 ⟨q, hq, hK⟩
    obtain ⟨σ, rfl⟩ := (isNonConflictingRealization_linear_iff n q').1 hq'
    rw [oosValue_linear n (fun l => (hOsmem _ (List.get_mem _ _)).2.2.2)] at hK'
    simp only [hsum σ] at hK'
    exact exists_indepSet_of_le σ (by exact_mod_cast hK')
  · rintro ⟨s, hs⟩
    obtain ⟨σ, hσ⟩ := le_of_indepSet hs
    refine ⟨⟨n, rfl⟩, List.nodup_ofFn.2 fun i j h => Fin.ext (by
      simpa [linearGenome] using congrArg AssemblyPoint.fst h), fun o ho => ?_, ?_⟩
    · simp only [get_ofFn_linearGenome, scaffolds_cast]
      exact ⟨(hOsmem o ho).1, (hOsmem o ho).2.1, (hOsmem o ho).2.2.1⟩
    · simp only [get_ofFn_linearGenome]
      refine (exists_value_cast _ (linearGenome n) _ _ _).2
        ⟨linearRealization n σ, isNonConflictingRealization_linearRealization n σ, ?_⟩
      rw [oosValue_linear n (fun l => (hOsmem _ (List.get_mem _ _)).2.2.2)]
      simp only [hsum σ]
      exact_mod_cast hσ

/-- **Correctness of the reduction.** For every bit string `x`, INDEPENDENT-SET accepts `x`
exactly when the OOS problem on a linear genome accepts `reduceOOS x`. -/
theorem indSetDec_eq_oosLinearDec_reduceOOS (x : List Bool) :
    indSetDec x = oosLinearDec (reduceOOS x) := by
  unfold reduceOOS
  split
  · next k n bits hx =>
    rw [decodeKG_eq_some_iff] at hx
    subst hx
    split_ifs with hlen
    · apply Bool.eq_iff_iff.2
      rw [indSetDec, kgDec_encodeKG_eq_true, oosLinearDec_bitEncode_oosOf]
      exact ⟨fun h => h.2, fun h => ⟨hlen, h⟩⟩
    · rw [oosLinearDec_nil, Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
      exact fun h => hlen h.1
  · next hx =>
    rw [oosLinearDec_nil]
    exact kgDec_of_decodeKG_eq_none hx

end Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.IndSetReduction
