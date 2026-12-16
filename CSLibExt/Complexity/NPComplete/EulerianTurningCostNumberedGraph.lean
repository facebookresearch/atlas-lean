/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEncoding
public import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Encoding a loopless zero-one turning-cost graph on numbered vertices

A list entry gives the endpoint numbers of each edge in order. For costs use one record per
unordered pair of edge numbers by enumerating pairs in increasing order, including the diagonal
if the supplied costs require it. Only costs equal to one are stored. The bound is zero.
-/

@[expose] public section

open scoped NNRat

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- **Loopless numbered multigraph with zero-one turning costs.**
A loopless graph with numbered vertices, indexed edges, and zero-one turning costs. The
endpoint function gives an ordered presentation of each edge's unordered endpoint pair.

Source: introduced here. -/
structure NumberedGraph (n m : ℕ) where
  /-- Endpoints of the numbered edges, in an arbitrary supplied order. -/
  endpoint : Fin m → Fin n × Fin n
  /-- Each edge has distinct endpoints. -/
  loopless : ∀ e, (endpoint e).1 ≠ (endpoint e).2
  /-- The cost of any unordered pair at a vertex. -/
  weight : TurningCosts (Fin n) (Fin m)
  /-- Every cost is zero or one. -/
  zero_one : ∀ v p, weight v p = 0 ∨ weight v p = 1
  /-- An optional explicit list of candidate turns, in the order to emit them. With no list,
  scan all numbered triples. -/
  turnCandidates : Option (List (Fin n × Fin m × Fin m)) := none
  /-- An explicit candidate list must not repeat a triple. -/
  turnCandidates_nodup : ∀ ks, turnCandidates = some ks → ks.Nodup := by simp
  /-- Every sorted pair of cost one occurs in an explicit candidate list. -/
  turnCandidates_cover : ∀ ks, turnCandidates = some ks → ∀ v e f,
    e ≤ f → weight v s(e, f) = 1 → (v, e, f) ∈ ks := by simp

namespace NumberedGraph

variable {n m : ℕ} (G : NumberedGraph n m)

/- The edge-indexed multigraph of the numbered graph. -/
def graph : EdgeIndexedMultigraph (Fin n) (Fin m) where
  ends e := s((G.endpoint e).1, (G.endpoint e).2)
  loopless e v h := by
    rcases Sym2.eq_iff.mp h with h | h <;> exact G.loopless e (h.1.trans h.2.symm)

/- The data for one edge entry, retaining the given orientation for printing. -/
def edgeEntry (e : Fin m) : ℕ × ℕ := ((G.endpoint e).1.val, (G.endpoint e).2.val)

/- List edges in their index order. -/
def edgeRows : List (ℕ × ℕ) := List.ofFn G.edgeEntry

/- List keys for the turns of cost one, with the smaller edge index first. -/
def costKeys : List (Fin n × Fin m × Fin m) :=
  (G.turnCandidates.getD ((List.finRange n).product ((List.finRange m).product (List.finRange m))))
    |>.filter (fun k => decide (k.2.1 ≤ k.2.2 ∧ G.weight k.1 s(k.2.1, k.2.2) = 1))

@[simp]
theorem mem_costKeys (v : Fin n) (a b : Fin m) :
    (v, a, b) ∈ G.costKeys ↔ a ≤ b ∧ G.weight v s(a, b) = 1 := by
  simp only [costKeys, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases hc : G.turnCandidates with
  | none => simp
  | some ks => exact G.turnCandidates_cover ks hc v a b h.1 h.2

private theorem costKeys_nodup : G.costKeys.Nodup := by
  unfold costKeys
  apply List.Nodup.filter
  cases hc : G.turnCandidates with
  | none =>
    exact (List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _))
  | some ks => exact G.turnCandidates_nodup ks hc

/- Turn each cost key into a canonical table row of cost `1 / 1`. -/
def costRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  G.costKeys.map fun k => (k.1.val, k.2.1.val, k.2.2.val, 1, 1)

/-- **Canonical instance data for a numbered turning-cost graph.**
The instance `(n, E, C, 0, 1)` records the vertex count `n`, the edge and cost tables, and a
bound of `0 / 1`. `E` lists the endpoints of each edge in edge-index order and in their supplied
orientation. The cost table `C` has one row `(v, e, f, 1, 1)` for each cost-one key with
`e ≤ f`, in filtered candidate order, or in lexicographic key order if no candidate list is
supplied. Unlisted pairings are interpreted as zero.

Source: introduced here. -/
def instanceData : TurningCostInstance := (n, G.edgeRows, G.costRows, 0, 1)

theorem instanceData_edgeLength : G.instanceData.2.1.length = m := List.length_ofFn

theorem instanceData_edgesValid : G.instanceData.EdgesValid := by
  intro p hp
  change p ∈ G.edgeRows at hp
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨(G.endpoint e).1.isLt, (G.endpoint e).2.isLt, fun h => G.loopless e (Fin.ext h)⟩

/-- **Numbered turning-cost data is well formed.**
All table entries use a unique canonical pair and have denominator one.

Source: derived here. -/
theorem instanceData_wellFormed : G.instanceData.WellFormed := by
  refine ⟨G.instanceData_edgesValid, ?_, ?_, by change 0 < (1 : ℕ); decide⟩
  · change ((G.costKeys.map fun k => (k.1.val, k.2.1.val, k.2.2.val, 1, 1)).map
        fun c => (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)).Nodup
    rw [List.map_map]
    apply List.Nodup.map_on _ G.costKeys_nodup
    rintro ⟨v, a, b⟩ hv ⟨w, c, d⟩ hw h
    have hab : a.val ≤ b.val := (G.mem_costKeys v a b).mp hv |>.1
    have hcd : c.val ≤ d.val := (G.mem_costKeys w c d).mp hw |>.1
    change (v.val, min a.val b.val, max a.val b.val) =
      (w.val, min c.val d.val, max c.val d.val) at h
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Prod.ext (Fin.ext (congrArg (fun k : ℕ × ℕ × ℕ => k.2.1) h))
        (Fin.ext (congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) h)))
  · intro c hc
    change c ∈ G.costRows at hc
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
    change 0 < (1 : ℕ)
    decide

theorem instanceData_zeroOne : G.instanceData.IsZeroOne := by
  refine ⟨?_, rfl⟩
  intro c hc
  change c ∈ G.costRows at hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  exact Or.inr rfl

theorem instanceData_bound_zero : G.instanceData.bound = 0 := by
  change (0 : ℚ≥0) / 1 = 0
  rw [zero_div]

/- The encoded graph relabels the original numbered graph without changing any edge index. -/
def instanceData_relabeling : Relabeling G.graph
    (G.instanceData.multigraph G.instanceData_edgesValid) where
  vertex := Equiv.refl _
  edge := finCongr G.instanceData_edgeLength.symm
  ends_eq e := by
    have hget : G.edgeRows.get (e.cast (List.length_ofFn (f := G.edgeEntry)).symm) =
        G.edgeEntry e := by
      have he : e.val < (List.ofFn G.edgeEntry).length := by rw [List.length_ofFn]; exact e.isLt
      change (List.ofFn G.edgeEntry)[e.val]'he = G.edgeEntry e
      rw [List.getElem_ofFn]
    have hleft : (G.instanceData.2.1.get (e.cast G.instanceData_edgeLength.symm)).1 =
        (G.endpoint e).1.val := congrArg Prod.fst hget
    have hright : (G.instanceData.2.1.get (e.cast G.instanceData_edgeLength.symm)).2 =
        (G.endpoint e).2.val := congrArg Prod.snd hget
    change s(⟨_, _⟩, ⟨_, _⟩) = Sym2.map id s((G.endpoint e).1, (G.endpoint e).2)
    rw [Sym2.map_id, id_eq]
    exact congrArg₂ Sym2.mk (Fin.ext hleft) (Fin.ext hright)

/- Looking up the two edge numbers of a pair recovers its weight. The row may store the edges in
either order, and zero weights have no row. -/
theorem instanceData_pairCost (v : Fin n) (a b : Fin m) :
    G.instanceData.pairCost v.val a.val b.val = G.weight v s(a, b) := by
  let matchRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool := decide
    (row.1 = v.val ∧ ((row.2.1 = a.val ∧ row.2.2.1 = b.val) ∨
      (row.2.1 = b.val ∧ row.2.2.1 = a.val)))
  change (match G.costRows.find? matchRow with
    | some c => (c.2.2.2.1 : ℚ≥0) / c.2.2.2.2
    | none => 0) = G.weight v s(a, b)
  cases hf : G.costRows.find? matchRow with
  | some row =>
    have hmem := List.mem_of_find?_eq_some hf
    have hmatch := List.find?_some hf
    obtain ⟨⟨x, e, f⟩, hk, rfl⟩ := List.mem_map.mp hmem
    have hweight := ((G.mem_costKeys x e f).mp hk).2
    have hh : x.val = v.val ∧
        ((e.val = a.val ∧ f.val = b.val) ∨ (e.val = b.val ∧ f.val = a.val)) :=
      of_decide_eq_true hmatch
    have hv : x = v := Fin.ext hh.1
    subst x
    rcases hh.2 with ⟨he, hfr⟩ | ⟨he, hfr⟩
    · rw [Fin.ext he, Fin.ext hfr] at hweight
      change (1 : ℚ≥0) / 1 = G.weight v s(a, b)
      rw [div_one, hweight]
    · rw [Fin.ext he, Fin.ext hfr, Sym2.eq_swap] at hweight
      change (1 : ℚ≥0) / 1 = G.weight v s(a, b)
      rw [div_one, hweight]
  | none =>
    change (0 : ℚ≥0) = G.weight v s(a, b)
    rcases G.zero_one v s(a, b) with hzero | hone
    · exact hzero.symm
    · exfalso
      have hrow (e f : Fin m) (hle : e ≤ f) (hw : G.weight v s(e, f) = 1) :
          (v.val, e.val, f.val, 1, 1) ∈ G.costRows :=
        List.mem_map.mpr ⟨(v, e, f), (G.mem_costKeys v e f).mpr ⟨hle, hw⟩, rfl⟩
      rcases le_total a b with hab | hba
      · exact (List.find?_eq_none.mp hf) _ (hrow a b hab hone)
          (decide_eq_true ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · have hw : G.weight v s(b, a) = 1 := by rwa [Sym2.eq_swap]
        exact (List.find?_eq_none.mp hf) _ (hrow b a hba hw)
          (decide_eq_true ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)

/- Numbering and encoding preserve every unordered turn cost. -/
theorem instanceData_relabeling_costs (v : Fin n) (p : Sym2 (Fin m)) :
    G.instanceData.costs (G.instanceData_relabeling.vertex v)
      (Sym2.map G.instanceData_relabeling.edge p) = G.weight v p := by
  obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
  change s(a, b) = p at hp
  subst p
  rw [Sym2.map_mk]
  exact G.instanceData_pairCost v a b

/-- **The numbered instance accepts exactly when it has a zero-cost circuit.**
A numbered graph with positive even degrees bounded by eight is accepted on its canonical
encoding exactly when it has a zero-cost Eulerian circuit.

Source: derived here. -/
theorem instanceData_accepts_iff
    (hd : ∀ v, 0 < G.graph.degree v ∧ Even (G.graph.degree v) ∧ G.graph.degree v ≤ 8) :
    zeroOneEulerianTurningCostMaxDegreeEightDec
      (MetaMathlibExt.BitstringEncoding.bitEncode G.instanceData) = true ↔
      ∃ (v : Fin n) (p : G.graph.IndexedWalk v v), p.IsEulerian ∧ p.turningCost G.weight = 0 :=
  degreeEightDec_bitEncode_eq_true_iff G.graph G.weight G.instanceData G.instanceData_wellFormed
    G.instanceData_zeroOne G.instanceData_bound_zero G.instanceData_relabeling
    G.instanceData_relabeling_costs hd

end NumberedGraph

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
