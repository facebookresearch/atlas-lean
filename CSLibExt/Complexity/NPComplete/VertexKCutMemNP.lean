/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# VERTEX K-CUT belongs to NP

A certificate for an instance `(n, E, P, w, K)` is a pair of lists. The first gives, for each
vertex `v < n` in order, a row `(ℓᵥ, sᵥ)`. A label `ℓᵥ = 0` puts `v` in the cut `C`, and `sᵥ` is
then the weight `w(v)`; otherwise `sᵥ = 0`. The second list repeats the numbers `sᵥ`, so that its
sum is the weight of `C`. The check `check i c` asks that the edge list describes a simple graph on
`n` vertices (the check of a GRAPH COLORING certificate, `GraphColoring.Verification.ok`, with the
edge list itself as the colors and `n` colors), that there are `n` weights and `K ≠ 0`, that the
rows match the weights and the second list, that the two ends of every edge are in `C` or carry
equal labels, that the two vertices of every pair are outside `C` and carry different labels, and
that the second list sums to at most `K`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  vertex k-cut of weight at most `K`, the vertices of label `0` (labels stay equal along every
  path that avoids the cut), and a well-formed instance with such a cut `C` passes the certificate
  that labels each vertex outside `C` by the number of its connected component in the graph
  without `C`. That certificate has at most `16 (|x| + 1)²` bits on an encoding `x`
  (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the polynomial-time GRAPH COLORING
  check `GraphColoring.Verification.gcCheck` and the sum of a framed list of numbers that the
  PARTITION-to-SUBSET-SUM map writes (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `vertexKCut_mem_NP`: VERTEX K-CUT belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (field polyField field_delimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a row `(ℓᵥ, sᵥ)` for each vertex `v`, and the list of the numbers `sᵥ`. -/
private abbrev Certificate := List (ℕ × ℕ) × List ℕ

/-- The label of the vertex `v`: the first entry of its row, `0` if it has none. -/
private def label (rows : List (ℕ × ℕ)) (v : ℕ) : ℕ := (rows.getD v (0, 0)).1

/-- A row `r = (ℓ, s)` of a vertex of weight `w`: `s = w` when `ℓ = 0`, and `s = 0` otherwise. -/
private def cutRowOk (r : ℕ × ℕ) (w : ℕ) : Bool :=
  if r.1 = 0 then decide (r.2 = w) else decide (r.2 = 0)

/-- Both ends of the edge `e` have rows, and one of them is in the cut or both labels agree. -/
private def cutEdgeOk (rows : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < rows.length) && decide (e.2 < rows.length) &&
    (decide (label rows e.1 = 0) || decide (label rows e.2 = 0) ||
      decide (label rows e.1 = label rows e.2))

/-- Both vertices of the pair `p` have rows, are outside the cut, and have different labels. -/
private def cutPairOk (rows : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < rows.length) && decide (p.2 < rows.length) && !decide (label rows p.1 = 0) &&
    !decide (label rows p.2 = 0) && !decide (label rows p.1 = label rows p.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : VertexKCutInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && decide (i.2.2.2.1.length = i.1) &&
    !decide (i.2.2.2.2 = 0) &&
    (decide (c.1.length = i.2.2.2.1.length) &&
      (c.1.zip i.2.2.2.1).all fun p => cutRowOk p.1 p.2) &&
    (decide (c.1.length = c.2.length) && (c.1.zip c.2).all fun p => decide (p.1.2 = p.2)) &&
    i.2.1.all (cutEdgeOk c.1) && i.2.2.1.all (cutPairOk c.1) &&
    !decide (i.2.2.2.2 < c.2.sum)

/-! ### The graph part: the GRAPH COLORING check with the edges as colors -/

private theorem ok_self_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n es es = true ↔
      es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  constructor
  · intro h
    exact (GraphColoring.Verification.sound h).1
  · rintro ⟨hnd, hes⟩
    have hrecs : GraphColoring.Verification.recs es es = es.map fun e => (e.1, e.2, e.1, e.2) :=
      List.zipWith_self
    simp only [GraphColoring.Verification.ok, hrecs, Bool.and_eq_true, beq_self_eq_true,
      true_and, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨⟨?_, fun e he => ?_⟩, ?_⟩
    · by_cases hn : n = 0 <;> simp [hn]
    · obtain ⟨h₁, h₂, h₃, -⟩ := hes e he
      rw [GraphColoring.Verification.single_iff]
      exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
    · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {e f} he hf hne => ?_) hnd
      rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hes e he).2.2.2 ?_, fun h => h,
        fun h => h, fun h => h, fun h => h⟩
      have hf' : (e.2, e.1) = f := Prod.ext h.2 h.1
      exact hf' ▸ hf

/-! ### Labels along paths that avoid the cut -/

/-- Labels agree along every path of the graph induced on a set of vertices with nonzero labels,
when every edge has an end of label `0` or equal labels at its ends. -/
private theorem label_eq_of_reachable {n : ℕ} {E rows : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, cutEdgeOk rows e = true) {S : Set (Fin n)}
    (hS : ∀ v ∈ S, label rows (v : ℕ) ≠ 0) {a b : S}
    (h : ((Cslib.Complexity.Karp.edgeGraph n E).induce S).Reachable a b) :
    label rows ((a : Fin n) : ℕ) = label rows ((b : Fin n) : ℕ) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons u v t hadj w ih =>
    rw [← ih]
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    have hu := hS _ u.2
    have hv := hS _ v.2
    rcases hadj.2 with he | he
    · have := hE _ he
      simp only [cutEdgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with (h | h) | h
      · exact absurd h hu
      · exact absurd h hv
      · exact h
    · have := hE _ he
      simp only [cutEdgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with (h | h) | h
      · exact absurd h hv
      · exact absurd h hu
      · exact h.symm

/-! ### Sums over the cut -/

-- The second entries of rows for all vertices `v < n`, summed over `v`.
private theorem sum_snd_eq {n : ℕ} {rows : List (ℕ × ℕ)} (hl : rows.length = n) :
    (rows.map Prod.snd).sum = ∑ v : Fin n, (rows.getD v (0, 0)).2 := by
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro j h₁ h₂
  simp only [List.length_map] at h₁
  simp [List.getElem?_eq_getElem h₁]

-- Rows that match the weights put the weight of each vertex of label `0` in its second entry.
private theorem snd_eq_of_rowOk {rows : List (ℕ × ℕ)} {W : List ℕ} (hl : rows.length = W.length)
    (hr : ∀ p ∈ rows.zip W, cutRowOk p.1 p.2 = true) {v : ℕ} (hv : v < rows.length) :
    (rows.getD v (0, 0)).2 = if label rows v = 0 then W.getD v 0 else 0 := by
  have hmem : (rows[v], W[v]'(hl ▸ hv)) ∈ rows.zip W := by
    have := List.getElem_mem (l := rows.zip W) (n := v)
      (by rw [List.length_zip, ← hl, Nat.min_self]; exact hv)
    simpa [List.getElem_zip] using this
  have := hr _ hmem
  simp only [cutRowOk] at this
  rw [label, List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ (hl ▸ hv)]
  split_ifs at this ⊢ <;> simpa using this

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a vertex k-cut of
weight at most `K`: the vertices of label `0`. -/
private theorem check_sound {i : VertexKCutInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ VertexKCutFeasible i := by
  classical
  obtain ⟨n, E, P, W, K⟩ := i
  obtain ⟨rows, sel⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgc, hWn⟩, hK⟩, hrl, hr⟩, hsl, hs⟩, hE⟩, hP⟩, hsum⟩ := h
  rw [ok_self_iff] at hgc
  have hsel : sel = rows.map Prod.snd := by
    apply List.ext_getElem (by simp [hsl])
    intro j h₁ h₂
    have hmem : (rows[j]'(hsl ▸ h₁), sel[j]) ∈ rows.zip sel := by
      have := List.getElem_mem (l := rows.zip sel) (n := j)
        (by rw [List.length_zip, hsl, Nat.min_self]; exact h₁)
      simpa [List.getElem_zip] using this
    simpa using (hs _ hmem).symm
  have hrn : rows.length = n := hrl.trans hWn
  have hPs : ∀ p ∈ P, p.1 < n ∧ p.2 < n ∧ label rows p.1 ≠ 0 ∧ label rows p.2 ≠ 0 ∧
      label rows p.1 ≠ label rows p.2 := by
    intro p hp
    have := hP p hp
    simp only [cutPairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := this
    exact ⟨hrn ▸ h₁, hrn ▸ h₂, h₃, h₄, h₅⟩
  refine ⟨⟨hgc, fun p hp => ⟨(hPs p hp).1, (hPs p hp).2.1⟩, hWn, Nat.pos_of_ne_zero hK⟩,
    Finset.univ.filter fun v : Fin n => label rows v = 0, ?_, ?_, ?_⟩
  · intro v hv p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨-, -, h₁, h₂, -⟩ := hPs p hp
    exact ⟨fun he => h₁ (he ▸ hv), fun he => h₂ (he ▸ hv)⟩
  · rw [Finset.sum_filter]
    have hW : ∀ v : Fin n, (if label rows v = 0 then W.getD v 0 else 0) =
        (rows.getD v (0, 0)).2 := fun v =>
      (snd_eq_of_rowOk hrl hr (hrn ▸ v.isLt)).symm
    rw [Finset.sum_congr rfl fun v _ => hW v, ← sum_snd_eq hrn, ← hsel]
    exact Nat.le_of_not_lt hsum
  · intro p hp hs ht hsC htC hreach
    obtain ⟨-, -, -, -, hne⟩ := hPs p hp
    have hS : ∀ v ∈ ((Finset.univ.filter fun v : Fin n => label rows v = 0 :
        Finset (Fin n)) : Set (Fin n))ᶜ, label rows (v : ℕ) ≠ 0 := by
      intro v hv
      simpa using hv
    exact hne (label_eq_of_reachable hE hS hreach)

/-! ### Completeness -/

/-- The graph of `i` without the vertices of `C`. -/
private abbrev rest (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    SimpleGraph ↥((C : Set (Fin i.1))ᶜ) :=
  (Graph i).induce ((C : Set (Fin i.1))ᶜ)

/-- The number, from `1`, of the connected component of a vertex `a` of the graph without `C`,
under a fixed numbering of those components. -/
private noncomputable def componentLabel (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) : ℕ :=
  (Finite.equivFin (rest i C).ConnectedComponent ((rest i C).connectedComponentMk a) : ℕ) + 1

private theorem componentLabel_eq_iff (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a b : ↥((C : Set (Fin i.1))ᶜ)) :
    componentLabel i C a = componentLabel i C b ↔ (rest i C).Reachable a b := by
  rw [componentLabel, componentLabel, Nat.add_right_cancel_iff, Fin.val_inj,
    Equiv.apply_eq_iff_eq, SimpleGraph.ConnectedComponent.eq]

private theorem componentLabel_le (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) : componentLabel i C a ≤ i.1 := by
  have h₁ := (Finite.equivFin (rest i C).ConnectedComponent
    ((rest i C).connectedComponentMk a)).isLt
  have h₂ : Nat.card (rest i C).ConnectedComponent ≤ Nat.card ↥((C : Set (Fin i.1))ᶜ) :=
    Nat.card_le_card_of_surjective _ fun c => c.ind fun v => ⟨v, rfl⟩
  have h₃ : Nat.card ↥((C : Set (Fin i.1))ᶜ) ≤ i.1 := by
    have := Finite.card_subtype_le fun v : Fin i.1 => v ∈ ((C : Set (Fin i.1))ᶜ)
    rwa [Nat.card_eq_fintype_card (α := Fin i.1), Fintype.card_fin] at this
  rw [componentLabel]
  omega

open Classical in
/-- The label of a vertex `v` for a cut `C`: `0` in `C` (and for `v ≥ n`), and otherwise the
number of its connected component in the graph without `C`. -/
private noncomputable def labelOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : ℕ) : ℕ :=
  if h : v < i.1 then
    if hC : (⟨v, h⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) then componentLabel i C ⟨⟨v, h⟩, hC⟩
    else 0
  else 0

/-- The rows of the certificate of a cut `C`. -/
private noncomputable def rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    List (ℕ × ℕ) :=
  (List.range i.1).map fun v =>
    (labelOf i C v, if labelOf i C v = 0 then i.2.2.2.1.getD v 0 else 0)

/-- The certificate of a cut `C`. -/
private noncomputable def certOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) : Certificate :=
  (rowsOf i C, (rowsOf i C).map Prod.snd)

private theorem length_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    (rowsOf i C).length = i.1 := by
  simp [rowsOf]

private theorem getD_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) {v : ℕ}
    (hv : v < i.1) : (rowsOf i C).getD v (0, 0) =
      (labelOf i C v, if labelOf i C v = 0 then i.2.2.2.1.getD v 0 else 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_rowsOf] using hv)]
  simp [rowsOf]

private theorem label_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) {v : ℕ}
    (hv : v < i.1) : label (rowsOf i C) v = labelOf i C v := by
  rw [label, getD_rowsOf i C hv]

private theorem labelOf_eq_zero_iff (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : Fin i.1) :
    labelOf i C v = 0 ↔ v ∈ C := by
  classical
  by_cases hC : v ∈ C
  · have : (⟨(v : ℕ), v.isLt⟩ : Fin i.1) ∉ ((C : Set (Fin i.1))ᶜ) := by simpa using hC
    simp [labelOf, this, hC]
  · have : (⟨(v : ℕ), v.isLt⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hC
    simp [labelOf, componentLabel, this, hC]

private theorem labelOf_of_mem_compl (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) :
    labelOf i C ((a : Fin i.1) : ℕ) = componentLabel i C a := by
  classical
  have h : (⟨((a : Fin i.1) : ℕ), (a : Fin i.1).isLt⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := a.2
  simp only [labelOf, (a : Fin i.1).isLt, dite_true, h]

/-- **Completeness.** A well-formed instance with a vertex k-cut `C` of weight at most `K` passes
the certificate of `C`. -/
private theorem check_complete {i : VertexKCutInstance} (hw : WellFormed i) {C : Finset (Fin i.1)}
    (hC : ∀ v ∈ C, ∀ p ∈ i.2.2.1, p.1 ≠ (v : ℕ) ∧ p.2 ≠ (v : ℕ))
    (hsum : ∑ v ∈ C, i.2.2.2.1.getD v 0 ≤ i.2.2.2.2)
    (hcut : ∀ p ∈ i.2.2.1, ∀ hs : p.1 < i.1, ∀ ht : p.2 < i.1,
      ∀ hsC : (⟨p.1, hs⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ),
        ∀ htC : (⟨p.2, ht⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ),
          ¬ ((Graph i).induce ((C : Set (Fin i.1))ᶜ)).Reachable
            ⟨⟨p.1, hs⟩, hsC⟩ ⟨⟨p.2, ht⟩, htC⟩) :
    check i (certOf i C) = true := by
  classical
  obtain ⟨hgc, hP, hWn, hK⟩ := hw
  have hrl := length_rowsOf i C
  have hrows : ∀ p ∈ (rowsOf i C).zip i.2.2.2.1, cutRowOk p.1 p.2 = true := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, lt_min_iff] at hj
    rw [← hpj, List.getElem_zip]
    have hr : (rowsOf i C)[j] = (labelOf i C j, if labelOf i C j = 0 then
        i.2.2.2.1.getD j 0 else 0) := by simp [rowsOf]
    rw [hr, List.getD_eq_getElem _ _ hj.2]
    simp only [cutRowOk]
    split_ifs <;> simp
  have hsel : ∀ p ∈ (rowsOf i C).zip ((rowsOf i C).map Prod.snd), p.1.2 = p.2 := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_map, Nat.min_self] at hj
    rw [← hpj]
    simp
  have hedges : ∀ e ∈ i.2.1, cutEdgeOk (rowsOf i C) e = true := by
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := hgc.2 e he
    simp only [cutEdgeOk, hrl, h₁, h₂, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, label_rowsOf i C h₁, label_rowsOf i C h₂]
    by_cases hu : (⟨e.1, h₁⟩ : Fin i.1) ∈ C
    · exact Or.inl (Or.inl ((labelOf_eq_zero_iff i C ⟨e.1, h₁⟩).2 hu))
    by_cases hv : (⟨e.2, h₂⟩ : Fin i.1) ∈ C
    · exact Or.inl (Or.inr ((labelOf_eq_zero_iff i C ⟨e.2, h₂⟩).2 hv))
    have hu' : (⟨e.1, h₁⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hu
    have hv' : (⟨e.2, h₂⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hv
    have hadj : ((Graph i).induce ((C : Set (Fin i.1))ᶜ)).Adj ⟨⟨e.1, h₁⟩, hu'⟩
        ⟨⟨e.2, h₂⟩, hv'⟩ := by
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Graph,
        Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => h₃ (congrArg Fin.val h), Or.inl he⟩
    have e₁ := labelOf_of_mem_compl i C ⟨⟨e.1, h₁⟩, hu'⟩
    have e₂ := labelOf_of_mem_compl i C ⟨⟨e.2, h₂⟩, hv'⟩
    simp only at e₁ e₂
    exact Or.inr (by rw [e₁, e₂]; exact (componentLabel_eq_iff i C _ _).2 hadj.reachable)
  have hpairs : ∀ p ∈ i.2.2.1, cutPairOk (rowsOf i C) p = true := by
    intro p hp
    obtain ⟨hs, ht⟩ := hP p hp
    have hsC : (⟨p.1, hs⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by
      intro h
      exact (hC _ (by simpa using h) p hp).1 rfl
    have htC : (⟨p.2, ht⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by
      intro h
      exact (hC _ (by simpa using h) p hp).2 rfl
    simp only [cutPairOk, hrl, hs, ht, decide_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, label_rowsOf i C hs, label_rowsOf i C ht]
    have e₁ := labelOf_of_mem_compl i C ⟨⟨p.1, hs⟩, hsC⟩
    have e₂ := labelOf_of_mem_compl i C ⟨⟨p.2, ht⟩, htC⟩
    simp only at e₁ e₂
    rw [e₁, e₂]
    exact ⟨⟨by simp [componentLabel], by simp [componentLabel]⟩,
      fun h => hcut p hp hs ht hsC htC ((componentLabel_eq_iff i C _ _).1 h)⟩
  have hsnd : ((rowsOf i C).map Prod.snd).sum = ∑ v ∈ C, i.2.2.2.1.getD v 0 := by
    rw [sum_snd_eq hrl, ← Finset.sum_filter_of_ne (p := fun v => v ∈ C) ?_]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [getD_rowsOf i C v.isLt, (labelOf_eq_zero_iff i C v).2 hv]
      simp
    · intro v _ hv
      by_contra hvC
      have h0 : labelOf i C v ≠ 0 := fun h => hvC ((labelOf_eq_zero_iff i C v).1 h)
      rw [getD_rowsOf i C v.isLt] at hv
      simp [h0] at hv
  change check i (rowsOf i C, (rowsOf i C).map Prod.snd) = true
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.length_map]
  exact ⟨⟨⟨⟨⟨⟨⟨(ok_self_iff _ _).2 hgc, hWn⟩, Nat.pos_iff_ne_zero.1 hK⟩, hrl.trans hWn.symm,
    hrows⟩, trivial, hsel⟩, hedges⟩, hpairs⟩, by omega⟩

/-! ### The sum of a framed list of numbers -/

-- The binary code of the sum of the numbers that a framed list holds. The PARTITION-to-SUBSET-SUM
-- map writes that sum as the first field of its output, so this is a polynomial-time sum.
private def sumBits (y : List Bool) : List Bool :=
  field true false (Partition.reduceToSubsetSum y)

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem decodeNat_sumBits {y : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) y = some as) : decodeNat (sumBits y) = as.sum := by
  rw [sumBits, Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

/-! ### The check on raw bit strings -/

-- The fields of an encoded instance `(n, E, P, w, K)`: the payloads of `n`, `E`, `P` and `w`, and
-- the bits of `K`.
private def nBits (x : List Bool) : List Bool := firstFrame x

private def eBits (x : List Bool) : List Bool := firstFrame (afterFrame x)

private def pBits (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame x))

private def wBits (x : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame x)))

private def kBits (x : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame x)))

-- The GRAPH COLORING instance `(n, E, n)` of an encoded instance.
private def gcBits (x : List Bool) : List Bool :=
  delimit (nBits x) ++ (delimit (eBits x) ++ nBits x)

-- A row `r` against the weight `w`, read on `delimit c ++ delimit r ++ w`.
private def cutRowOkRaw (_c r w : List Bool) : Bool :=
  if (firstFrame r).isEmpty then decide (decodeNat (afterFrame r) = decodeNat w)
  else (afterFrame r).isEmpty

-- The second entry of a row `r` is `s`, read on `delimit c ++ delimit r ++ s`.
private def sndEqRaw (_c r s : List Bool) : Bool :=
  decide (decodeNat (afterFrame r) = decodeNat s)

-- The label of the vertex `u` in the rows `c`.
private def labelRaw (c u : List Bool) : List Bool := firstFrame (frameAt u c)

-- An edge `e` against the rows `c`, read on `delimit c ++ e`.
private def cutEdgeOkRaw (c e : List Bool) : Bool :=
  frameLt (firstFrame e) c && frameLt (afterFrame e) c &&
    ((labelRaw c (firstFrame e)).isEmpty || (labelRaw c (afterFrame e)).isEmpty ||
      decide (decodeNat (labelRaw c (firstFrame e)) = decodeNat (labelRaw c (afterFrame e))))

-- A pair `p` against the rows `c`, read on `delimit c ++ p`.
private def cutPairOkRaw (c p : List Bool) : Bool :=
  frameLt (firstFrame p) c && frameLt (afterFrame p) c && !(labelRaw c (firstFrame p)).isEmpty &&
    !(labelRaw c (afterFrame p)).isEmpty &&
    !decide (decodeNat (labelRaw c (firstFrame p)) = decodeNat (labelRaw c (afterFrame p)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcBits x) (eBits x) && frameCountEq (nBits x) (wBits x) &&
    !(kBits x).isEmpty &&
    all2 cutRowOkRaw [] (firstFrame w) (wBits x) &&
    all2 sndEqRaw [] (firstFrame w) (afterFrame w) &&
    allF cutEdgeOkRaw (firstFrame w) (eBits x) && allF cutPairOkRaw (firstFrame w) (pBits x) &&
    !decide (decodeNat (kBits x) < decodeNat (sumBits (afterFrame w)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := VertexKCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]

private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hp, hr]

private theorem cutRowOkRaw_eq {r w : List Bool} {row : ℕ × ℕ} {v : ℕ}
    (hr : bitDecode r = some row) (hw : bitDecode (α := ℕ) w = some v) :
    cutRowOkRaw [] r w = cutRowOk row v := by
  obtain ⟨l, s⟩ := row
  obtain ⟨hl, hs⟩ := decode_pair_fields hr
  simp only [cutRowOkRaw, cutRowOk, isEmpty_eq_decide, decodeNat_eq_of_decode hl,
    decodeNat_eq_of_decode hs, decodeNat_eq_of_decode hw, decide_eq_true_eq]

private theorem sndEqRaw_eq {r t : List Bool} {row : ℕ × ℕ} {v : ℕ}
    (hr : bitDecode r = some row) (ht : bitDecode (α := ℕ) t = some v) :
    sndEqRaw [] r t = decide (row.2 = v) := by
  obtain ⟨l, s⟩ := row
  obtain ⟨-, hs⟩ := decode_pair_fields hr
  simp only [sndEqRaw, decodeNat_eq_of_decode hs, decodeNat_eq_of_decode ht]

private theorem labelRaw_eq {c u : List Bool} {rows : List (ℕ × ℕ)}
    (hc : bitDecode c = some rows) (hu : decodeNat u < rows.length) :
    decodeNat (labelRaw c u) = label rows (decodeNat u) := by
  have h := frameAt_decode hc hu
  obtain ⟨h₁, -⟩ := decode_pair_fields (a := rows[decodeNat u].1) (b := rows[decodeNat u].2) h
  rw [labelRaw, decodeNat_eq_of_decode h₁, label, List.getD_eq_getElem _ _ hu]

private theorem cutEdgeOkRaw_eq {c e : List Bool} {rows : List (ℕ × ℕ)} {edge : ℕ × ℕ}
    (hc : bitDecode c = some rows) (he : bitDecode e = some edge) :
    cutEdgeOkRaw c e = cutEdgeOk rows edge := by
  obtain ⟨u, v⟩ := edge
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  have eu := decodeNat_eq_of_decode hu
  have ev := decodeNat_eq_of_decode hv
  simp only [cutEdgeOkRaw, cutEdgeOk, frameLt_decode hc, eu, ev]
  by_cases h₁ : u < rows.length
  · by_cases h₂ : v < rows.length
    · simp only [isEmpty_eq_decide, labelRaw_eq hc (eu ▸ h₁), labelRaw_eq hc (ev ▸ h₂), eu, ev]
    · simp [h₂]
  · simp [h₁]

private theorem cutPairOkRaw_eq {c p : List Bool} {rows : List (ℕ × ℕ)} {pair : ℕ × ℕ}
    (hc : bitDecode c = some rows) (hp : bitDecode p = some pair) :
    cutPairOkRaw c p = cutPairOk rows pair := by
  obtain ⟨s, t⟩ := pair
  obtain ⟨hs, ht⟩ := decode_pair_fields hp
  have es := decodeNat_eq_of_decode hs
  have et := decodeNat_eq_of_decode ht
  simp only [cutPairOkRaw, cutPairOk, frameLt_decode hc, es, et]
  by_cases h₁ : s < rows.length
  · by_cases h₂ : t < rows.length
    · simp only [isEmpty_eq_decide, labelRaw_eq hc (es ▸ h₁), labelRaw_eq hc (et ▸ h₂), es, et]
    · simp [h₂]
  · simp [h₁]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : VertexKCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, P, W, K⟩ := i
  obtain ⟨rows, sel⟩ := c
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hW, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hR, hS⟩ := decode_pair_fields hw
  have hn' : bitDecode (α := ℕ) (nBits x) = some n := hn
  have hE' : bitDecode (α := List (ℕ × ℕ)) (eBits x) = some E := hE
  have hP' : bitDecode (α := List (ℕ × ℕ)) (pBits x) = some P := hP
  have hW' : bitDecode (α := List ℕ) (wBits x) = some W := hW
  have hK' : bitDecode (α := ℕ) (kBits x) = some K := hK
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance) (gcBits x) = some (n, E, n) :=
    decode_delimit_append hn' (decode_delimit_append hE' hn')
  simp only [checkRaw, check, GraphColoring.Verification.gcCheck, hgc, hE',
    frameCountEq_decode hW', decodeNat_eq_of_decode hn', isEmpty_eq_decide,
    decodeNat_eq_of_decode hK',
    all2_decode hR hW' (fun r t row v hr ht => cutRowOkRaw_eq hr ht),
    all2_decode hR hS (fun r t row v hr ht => sndEqRaw_eq hr ht),
    allF_decode hE' (fun e edge he => cutEdgeOkRaw_eq hR he),
    allF_decode hP' (fun p pair hp => cutPairOkRaw_eq hR hp), decodeNat_sumBits hS]

private theorem verify_of_decode {x w : List Bool} {i : VertexKCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := VertexKCutInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime fun s => nBits (X s) := hX.comp hF
  have he : IsPolyTime fun s => eBits (X s) := (hX.comp hA).comp hF
  have hp : IsPolyTime fun s => pBits (X s) := ((hX.comp hA).comp hA).comp hF
  have hw : IsPolyTime fun s => wBits (X s) := (((hX.comp hA).comp hA).comp hA).comp hF
  have hk : IsPolyTime fun s => kBits (X s) := (((hX.comp hA).comp hA).comp hA).comp hA
  have hR : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have hS : IsPolyTime fun s => afterFrame (W s) := hW.comp hA
  have hgcIn : IsPolyTime fun s => gcBits (X s) := polyPack hn (polyPack he hn)
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (gcBits (X s)) (eBits (X s)) :=
    (polyPair hgcIn he).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hcount : IsPolyTime fun s => frameCountEq (nBits (X s)) (wBits (X s)) :=
    polyFrameCountEq hn hw
  have hK0 : IsPolyTime fun s => !(kBits (X s)).isEmpty := polyNotB (hk.comp polyIsEmpty)
  have hRow : IsPolyTime fun s => cutRowOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (((hA.comp hF).comp hF).comp polyIsEmpty)
      (polyNatEq ((hA.comp hF).comp hA) (hA.comp hA)) (((hA.comp hF).comp hA).comp polyIsEmpty)
  have hrows : IsPolyTime fun s => all2 cutRowOkRaw [] (firstFrame (W s)) (wBits (X s)) :=
    polyAll2 hRow (polyConst []) hR hw
  have hSnd : IsPolyTime fun s => sndEqRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((hA.comp hF).comp hA) (hA.comp hA)
  have hsel : IsPolyTime fun s => all2 sndEqRaw [] (firstFrame (W s)) (afterFrame (W s)) :=
    polyAll2 hSnd (polyConst []) hR hS
  have hLu : IsPolyTime fun s => labelRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    (polyFrameAt (hA.comp hF) hF).comp hF
  have hLv : IsPolyTime fun s => labelRaw (firstFrame s) (afterFrame (afterFrame s)) :=
    (polyFrameAt (hA.comp hA) hF).comp hF
  have hEdge : IsPolyTime fun s => cutEdgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF))
      (combine Bool.or (combine Bool.or (hLu.comp polyIsEmpty) (hLv.comp polyIsEmpty))
        (polyNatEq hLu hLv))
  have hPair : IsPolyTime fun s => cutPairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF))
      (polyNotB (hLu.comp polyIsEmpty))) (polyNotB (hLv.comp polyIsEmpty)))
      (polyNotB (polyNatEq hLu hLv))
  have hedges : IsPolyTime fun s => allF cutEdgeOkRaw (firstFrame (W s)) (eBits (X s)) :=
    polyAllF hEdge hR he
  have hpairs : IsPolyTime fun s => allF cutPairOkRaw (firstFrame (W s)) (pBits (X s)) :=
    polyAllF hPair hR hp
  have hsum : IsPolyTime fun s =>
      !decide (decodeNat (kBits (X s)) < decodeNat (sumBits (afterFrame (W s)))) :=
    polyNotB (polyNatLt hk (hS.comp isPolyTime_sumBits))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hgc hcount) hK0) hrows) hsel) hedges) hpairs) hsum

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpairs : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable VertexKCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hpairs (polyDecodable_prod hpairs
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hpairs (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_of_mem_decode {y : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) y = some as) {a : ℕ} (ha : a ∈ as) : a.size ≤ y.length + 1 := by
  have hsum := sum_le_of_decode (fun a => a.size - 1) (fun b a hb => by
    have e := decodeNat_eq_of_decode hb
    have := size_decodeNat_le b
    rw [e] at this
    omega) h
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) ha)
  omega

private theorem labelOf_le (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : ℕ) :
    labelOf i C v ≤ i.1 := by
  classical
  unfold labelOf
  split_ifs with h hC
  · exact componentLabel_le _ _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

-- The entries of the rows of a cut are no longer in binary than `n` and a weight.
private theorem rowsOf_size_le (i : VertexKCutInstance) (C : Finset (Fin i.1)) {m : ℕ}
    (hWn : i.2.2.2.1.length = i.1) (hm : ∀ a ∈ i.2.2.2.1, a.size ≤ m) :
    ∀ r ∈ rowsOf i C, r.1.size ≤ i.1.size ∧ r.2.size ≤ m := by
  intro r hr
  simp only [rowsOf, List.mem_map, List.mem_range] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  refine ⟨Nat.size_le_size (labelOf_le i C v), ?_⟩
  dsimp only
  split_ifs
  · have hvW : v < i.2.2.2.1.length := hWn ▸ hv
    rw [List.getD_eq_getElem _ _ hvW]
    exact hm _ (List.getElem_mem hvW)
  · simp

-- The length of the certificate of a cut, in terms of the sizes of its entries.
private theorem length_certOf_le_aux (i : VertexKCutInstance) (C : Finset (Fin i.1)) {m : ℕ}
    (hWn : i.2.2.2.1.length = i.1) (hm : ∀ a ∈ i.2.2.2.1, a.size ≤ m) :
    (bitEncode (certOf i C)).length ≤
      2 * (i.1 * (4 * i.1.size + 2 * m + 3)) + 1 + i.1 * (2 * m + 1) := by
  have hrows := rowsOf_size_le i C hWn hm
  have h₁ : (bitEncode (rowsOf i C)).length ≤ (rowsOf i C).length * (4 * i.1.size + 2 * m + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    refine (List.sum_le_length_nsmul _ (4 * i.1.size + 2 * m + 3) fun x hx => ?_).trans_eq
      (by rw [List.length_map, smul_eq_mul])
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have := hrows r hr
    omega
  have h₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    ((rowsOf i C).map Prod.snd) m (fun a ha => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      exact (hrows r hr).2)
  rw [List.length_map, length_rowsOf] at h₂
  rw [length_rowsOf] at h₁
  have he : bitEncode (certOf i C) =
      delimit (bitEncode (rowsOf i C)) ++ bitEncode ((rowsOf i C).map Prod.snd) := rfl
  rw [he, List.length_append, length_delimit]
  omega

/-- **The certificate is short.** On an encoding `x` of an instance with one weight per vertex,
the certificate of any set of vertices has at most `16 (|x| + 1)²` bits. -/
private theorem length_certOf_le {x : List Bool} {i : VertexKCutInstance}
    (hx : bitDecode x = some i) (hWn : i.2.2.2.1.length = i.1) (C : Finset (Fin i.1)) :
    (bitEncode (certOf i C)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, P, W, K⟩ := i
  obtain ⟨Np, r₁, e₁, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, e₂, -, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Pp, r₃, e₃, -, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨Wp, Kp, e₄, hWp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  have l₁ : x.length = 2 * Np.length + 1 + r₁.length := by
    rw [e₁, List.length_append, length_delimit]
  have l₂ : r₁.length = 2 * Ep.length + 1 + r₂.length := by
    rw [e₂, List.length_append, length_delimit]
  have l₃ : r₂.length = 2 * Pp.length + 1 + r₃.length := by
    rw [e₃, List.length_append, length_delimit]
  have l₄ : r₃.length = 2 * Wp.length + 1 + Kp.length := by
    rw [e₄, List.length_append, length_delimit]
  have hsn : n.size ≤ Np.length + 1 := by
    have := size_decodeNat_le Np
    rwa [show decodeNat Np = n from Option.some.inj hNp] at this
  have hWl : W.length ≤ Wp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hWp
  have h := length_certOf_le_aux (n, E, P, W, K) C hWn (fun a ha => size_le_of_mem_decode hWp ha)
  dsimp only at h hWn
  generalize x.length = X at *
  have hn : n ≤ X := by omega
  have h₁ : n * (4 * n.size + 2 * (Wp.length + 1) + 3) ≤ X * (6 * X + 9) :=
    Nat.mul_le_mul hn (by omega)
  have h₂ : n * (2 * (Wp.length + 1) + 1) ≤ X * (2 * X + 3) := Nat.mul_le_mul hn (by omega)
  nlinarith

/-- **VERTEX K-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem vertexKCut_mem_NP :
    vertexKCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := VertexKCutInstance) x with
  | none =>
    have h0 : vertexKCutDec x = false := by
      unfold vertexKCutDec
      rw [hx]
    rw [h0]
    refine ⟨fun h => absurd h Bool.false_ne_true, fun ⟨w, _, hv⟩ => ?_⟩
    rw [verify_of_decode_none_left hx] at hv
    exact absurd hv Bool.false_ne_true
  | some i =>
    simp only [vertexKCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, C, hC, hsum, hcut⟩
      refine ⟨bitEncode (certOf i C), ?_, ?_⟩
      · simpa using length_certOf_le hx hw.2.2.1 C
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hC hsum hcut
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
