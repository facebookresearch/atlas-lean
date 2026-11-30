/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
import Mathlib.Data.Fintype.Pi

/-!
# Minimum cut with one vertex from each pair

An instance has `n` vertex pairs, nonnegative integer edge weights, and a cost
bound. A feasible cut takes exactly one vertex from every pair. Replacing each
edge of the original graph with an edge between opposite sides of its endpoint
pairs complements its crossing status, so the two cut weights add to the total.

## References

* W. Pan, D. Gong, D. Sun, and H. Luo, *HICANCER: accurate and complete cancer
  genome phasing with Hi-C reads*, Scientific Reports 11 (2021), 6609,
  Methods, Definition 1 and Theorem 1.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut

open MetaMathlibExt.BitstringEncoding

/-- A vertex is a pair index together with its side within that pair. -/
abbrev Vertex := ℕ × Bool

/-- A weighted edge has two endpoints and a nonnegative integer weight. -/
abbrev WeightedEdge := (Vertex × Vertex) × ℕ

/-- A decision instance specifies the number of pairs, edges, and maximum allowed cost. -/
abbrev Instance := ℕ × List WeightedEdge × ℕ

/-- The cut selects the endpoint whose side agrees with the choice at its pair. -/
def selected (choice : ℕ → Bool) (v : Vertex) : Bool := choice v.1 == v.2

/-- An edge crosses when exactly one endpoint is selected. -/
def crosses (choice : ℕ → Bool) (e : Vertex × Vertex) : Bool :=
  selected choice e.1 != selected choice e.2

/-- The total weight of edges crossing a paired cut. -/
def cutWeight (choice : ℕ → Bool) (edges : List WeightedEdge) : ℕ :=
  (edges.map fun e => if crosses choice e.1 then e.2 else 0).sum

/-- The edge list represents a simple undirected graph on the given vertex pairs. -/
def WellFormed (i : Instance) : Prop :=
  (i.2.1.map Prod.fst).Nodup ∧
    ∀ e ∈ i.2.1,
      e.1.1.1 < i.1 ∧ e.1.2.1 < i.1 ∧ e.1.1 ≠ e.1.2 ∧
        (e.1.2, e.1.1) ∉ i.2.1.map Prod.fst

/-- A choice on the actual pairs, extended with an unused value outside their range. -/
def extendChoice {n : ℕ} (choice : Fin n → Bool) (v : ℕ) : Bool :=
  if h : v < n then choice ⟨v, h⟩ else false

/-- Some paired cut has weight at most the decision bound. -/
def Feasible (i : Instance) : Prop :=
  ∃ choice : Fin i.1 → Bool, cutWeight (extendChoice choice) i.2.1 ≤ i.2.2

instance (i : Instance) : Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

instance (i : Instance) : Decidable (Feasible i) := by
  unfold Feasible
  infer_instance

/-- The canonical bitstring language of minimum multiple s-t cut. Malformed inputs are rejected. -/
def pairedMinCutDec : Cslib.Complexity.DecisionProblem := fun input =>
  match bitDecode (α := Instance) input with
  | none => false
  | some i => decide (WellFormed i ∧ Feasible i)

/-- A canonical encoding is accepted exactly for well-formed feasible instances. -/
theorem pairedMinCutDec_bitEncode_iff (i : Instance) :
    pairedMinCutDec (bitEncode i) = true ↔ WellFormed i ∧ Feasible i := by
  classical
  rw [pairedMinCutDec, bitDecode_bitEncode]
  simp

/-- An ordinary weighted edge, before replacing every vertex by a pair. -/
abbrev OrdinaryEdge := (ℕ × ℕ) × ℕ

/-- The total crossing weight of an ordinary cut. -/
def ordinaryCutWeight (choice : ℕ → Bool) (edges : List OrdinaryEdge) : ℕ :=
  (edges.map fun e => if choice e.1.1 != choice e.1.2 then e.2 else 0).sum

/-- Replace an ordinary edge by an edge between opposite sides of its endpoint pairs. -/
def liftEdges (edges : List OrdinaryEdge) : List WeightedEdge :=
  edges.map fun e => (((e.1.1, true), (e.1.2, false)), e.2)

/-- In the lifted graph, crossing weight is the original noncrossing weight. -/
theorem cutWeight_liftEdges_add_ordinary (choice : ℕ → Bool) (edges : List OrdinaryEdge) :
    cutWeight choice (liftEdges edges) + ordinaryCutWeight choice edges =
      (edges.map Prod.snd).sum := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    change (if crosses choice ((e.1.1, true), (e.1.2, false)) then e.2 else 0) +
        cutWeight choice (liftEdges edges) +
        ((if choice e.1.1 != choice e.1.2 then e.2 else 0) + ordinaryCutWeight choice edges) =
      e.2 + (edges.map Prod.snd).sum
    cases h : choice e.1.1 <;> cases k : choice e.1.2 <;>
      simp [crosses, selected, h, k] <;> omega

/-- The lifted edge list for the repository's unweighted MAXIMUM CUT instances. -/
def liftMaxCutEdges (i : MetaMathlibExt.Complexity.NPComplete.MaxCut.MaxCutInstance) :
    List WeightedEdge :=
  liftEdges (i.2.1.map fun e => (e, 1))

/-- For an unweighted instance, the total weight is the number of original edges. -/
theorem cutWeight_liftMaxCutEdges_add_ordinary (choice : ℕ → Bool)
    (i : MetaMathlibExt.Complexity.NPComplete.MaxCut.MaxCutInstance) :
    cutWeight choice (liftMaxCutEdges i) +
        ordinaryCutWeight choice (i.2.1.map fun e => (e, 1)) = i.2.1.length := by
  rw [liftMaxCutEdges, cutWeight_liftEdges_add_ordinary]
  simp [List.map_map, Function.comp_def]

end CSLibExt.Complexity.NPComplete.PairedMinCut
