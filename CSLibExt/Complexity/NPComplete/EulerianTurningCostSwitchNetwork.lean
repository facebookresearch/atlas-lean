/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRouting
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# The multigraph of a two-wire switch network

Each layer identifies the two switched wire positions at one vertex and leaves the other wire
positions separate. The graph has a distinct input and output endpoint for every wire. A selected
switch pairs the incoming edges to opposite outgoing edges; an unselected switch pairs them in
place. This definition does not depend on the switches that will be selected in a circuit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph

/-- A schedule for a network on `n` wires, with a distinct pair at every switch. -/
structure SwitchNetwork (n : ℕ) where
  /-- The list of layers, in input-to-output order. -/
  schedule : List (Fin n × Fin n)
  /-- Every switch joins two distinct wire positions. -/
  distinct : ∀ p ∈ schedule, p.1 ≠ p.2

namespace SwitchNetwork

variable {n : ℕ} (S : SwitchNetwork n)

/-- The fixed schedule that is sufficient to route every permutation of `n` wires. -/
def universal (n : ℕ) : SwitchNetwork n where
  schedule := switchSchedule n
  distinct _ h := switchSchedule_ne h

/-- One vertex in a layer: the second switched position is represented by the first position. -/
abbrev LayerVertex := {p : Fin S.schedule.length × Fin n // p.2 ≠ (S.schedule.get p.1).2}

/-- The vertices are input endpoints, layer vertices, and output endpoints. -/
abbrev Vertex := Fin n ⊕ (S.LayerVertex ⊕ Fin n)

/-- An edge is a wire position in one of the gaps between consecutive layers or endpoints. -/
abbrev Edge := Fin (S.schedule.length + 1) × Fin n

/-- The representative of a wire at a layer, merging the two switched wires. -/
def representative (k : Fin S.schedule.length) (w : Fin n) : Fin n :=
  if w = (S.schedule.get k).2 then (S.schedule.get k).1 else w

/-- The representative is always a retained vertex in that layer. -/
theorem representative_ne_second (k : Fin S.schedule.length) (w : Fin n) :
    S.representative k w ≠ (S.schedule.get k).2 := by
  unfold representative
  split
  · exact S.distinct _ (List.get_mem S.schedule k)
  · assumption

/-- The layer vertex at a specified wire. The switched wires give the same vertex. -/
def layer (k : Fin S.schedule.length) (w : Fin n) : S.Vertex :=
  .inr (.inl ⟨(k, S.representative k w), S.representative_ne_second k w⟩)

/-- Number the boundary and interior levels consecutively starting at the inputs. -/
def level : S.Vertex → ℕ
  | .inl _ => 0
  | .inr (.inl v) => v.val.1.val + 1
  | .inr (.inr _) => S.schedule.length + 1

/-- The endpoint of a wire segment toward the inputs. -/
def inputEnd (e : S.Edge) : S.Vertex :=
  if h : e.1.val = 0 then .inl e.2
  else S.layer ⟨e.1.val - 1, by have := e.1.isLt; omega⟩ e.2

/-- The endpoint of a wire segment toward the outputs. -/
def outputEnd (e : S.Edge) : S.Vertex :=
  if h : e.1.val < S.schedule.length then S.layer ⟨e.1.val, h⟩ e.2
  else .inr (.inr e.2)

@[simp]
theorem level_inputEnd (e : S.Edge) : S.level (S.inputEnd e) = e.1.val := by
  unfold inputEnd
  split
  · rename_i h
    exact h.symm
  · change e.1.val - 1 + 1 = e.1.val
    omega

@[simp]
theorem level_outputEnd (e : S.Edge) : S.level (S.outputEnd e) = e.1.val + 1 := by
  unfold outputEnd
  split
  · rfl
  · have := e.1.isLt
    change S.schedule.length + 1 = e.1.val + 1
    omega

/-- The two endpoint levels differ by one, so there are no loops. -/
def graph : EdgeIndexedMultigraph S.Vertex S.Edge where
  ends e := s(S.inputEnd e, S.outputEnd e)
  loopless e v h := by
    have he : S.inputEnd e = S.outputEnd e := by
      rcases Sym2.eq_iff.mp h with h | h <;> exact h.1.trans h.2.symm
    have hlevel := congrArg S.level he
    rw [S.level_inputEnd, S.level_outputEnd] at hlevel
    omega

/-- A layer vertex is determined by its layer index and the representative wire. -/
theorem layer_eq_iff {k l : Fin S.schedule.length} {i j : Fin n} :
    S.layer k i = S.layer l j ↔ k = l ∧ S.representative k i = S.representative l j := by
  simp [layer]

/-- The representative can only identify the two switched wires. -/
theorem representative_eq_iff (k : Fin S.schedule.length) (i j : Fin n)
    (hj : j ≠ (S.schedule.get k).2) : S.representative k i = j ↔
      i = j ∨ (i = (S.schedule.get k).2 ∧ (S.schedule.get k).1 = j) := by
  unfold representative
  by_cases hi : i = (S.schedule.get k).2
  · rw [ite_eq_left hi]
    constructor
    · exact fun h => Or.inr ⟨hi, h⟩
    · rintro (h | ⟨-, h⟩)
      · exact (hj (h.symm.trans hi)).elim
      · exact h
  · rw [ite_eq_right hi]
    simp only [hi, false_and, or_false]

/-- A segment in the gap after a layer has its input endpoint at that layer. -/
theorem inputEnd_eq_layer_of_gap (e : S.Edge) (k : Fin S.schedule.length)
    (h : e.1.val = k.val + 1) : S.inputEnd e = S.layer k e.2 := by
  unfold inputEnd
  split
  · omega
  · congr 1
    apply Fin.ext
    change e.1.val - 1 = k.val
    omega

/-- A segment in the gap before a layer has its output endpoint at that layer. -/
theorem outputEnd_eq_layer_of_gap (e : S.Edge) (k : Fin S.schedule.length)
    (h : e.1.val = k.val) : S.outputEnd e = S.layer k e.2 := by
  have hi := k.isLt
  unfold outputEnd
  split
  · congr 1
    exact Fin.ext h
  · omega

/-- A wire segment is incident to a layer vertex exactly when it is in one of the two adjacent
gaps and its wire is represented by that vertex at the layer. -/
theorem graph_inc_layer_iff (k : Fin S.schedule.length) (w : Fin n) (e : S.Edge) :
    S.graph.Inc (S.layer k w) e ↔
      (e.1.val = k.val ∨ e.1.val = k.val + 1) ∧
        S.representative k e.2 = S.representative k w := by
  change S.layer k w ∈ s(S.inputEnd e, S.outputEnd e) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · have hlevel := congrArg S.level h
      rw [S.level_inputEnd] at hlevel
      change k.val + 1 = e.1.val at hlevel
      rw [S.inputEnd_eq_layer_of_gap e k hlevel.symm, S.layer_eq_iff] at h
      exact ⟨Or.inr hlevel.symm, h.2.symm⟩
    · have hlevel := congrArg S.level h
      rw [S.level_outputEnd] at hlevel
      change k.val + 1 = e.1.val + 1 at hlevel
      have hg : e.1.val = k.val := by omega
      rw [S.outputEnd_eq_layer_of_gap e k hg, S.layer_eq_iff] at h
      exact ⟨Or.inl hg, h.2.symm⟩
  · rintro ⟨hg | hg, hrep⟩
    · right
      rw [S.outputEnd_eq_layer_of_gap e k hg, S.layer_eq_iff]
      exact ⟨rfl, hrep.symm⟩
    · left
      rw [S.inputEnd_eq_layer_of_gap e k hg, S.layer_eq_iff]
      exact ⟨rfl, hrep.symm⟩

/-- A layer vertex has degree four when it represents the switch and degree two otherwise. -/
theorem graph_degree_layer (k : Fin S.schedule.length) (w : Fin n) :
    S.graph.degree (S.layer k w) =
      if S.representative k w = (S.schedule.get k).1 then 4 else 2 := by
  let j := S.representative k w
  let wires : Set (Fin n) := if j = (S.schedule.get k).1 then {j, (S.schedule.get k).2} else {j}
  have hwires (i : Fin n) : S.representative k i = j ↔ i ∈ wires := by
    rw [S.representative_eq_iff k i j (S.representative_ne_second k w)]
    by_cases h : j = (S.schedule.get k).1
    · rw [show wires = {j, (S.schedule.get k).2} from ite_eq_left h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h.symm, and_true]
    · rw [show wires = {j} from ite_eq_right h]
      simp only [Set.mem_singleton_iff, Ne.symm h, and_false, or_false]
  have hset : {e | S.graph.Inc (S.layer k w) e} =
      ({k.castSucc, k.succ} : Set (Fin (S.schedule.length + 1))) ×ˢ wires := by
    ext e
    rcases e with ⟨l, i⟩
    simp only [Set.mem_ofPred_eq, S.graph_inc_layer_iff, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    change (l.val = k.val ∨ l.val = k.val + 1) ∧ S.representative k i = j ↔
      (l = k.castSucc ∨ l = k.succ) ∧ i ∈ wires
    rw [hwires, (show (l = k.castSucc) ↔ l.val = k.val from Fin.ext_iff),
      (show (l = k.succ) ↔ l.val = k.val + 1 from Fin.ext_iff)]
  have hne : k.castSucc ≠ k.succ := by
    intro h
    have ht := congrArg Fin.val h
    change k.val = k.val + 1 at ht
    omega
  rw [EdgeIndexedMultigraph.degree_eq_ncard_inc, hset, Set.ncard_prod, Set.ncard_pair hne]
  change 2 * wires.ncard = if j = (S.schedule.get k).1 then 4 else 2
  by_cases hs : j = (S.schedule.get k).1
  · rw [show wires = {j, (S.schedule.get k).2} from ite_eq_left hs,
      Set.ncard_pair (S.representative_ne_second k w), ite_eq_left hs]
  · rw [show wires = {j} from ite_eq_right hs, Set.ncard_singleton, ite_eq_right hs]

/-- The segment at the input of a wire is the only one incident to that input. -/
theorem graph_inc_input_iff (w : Fin n) (e : S.Edge) :
    S.graph.Inc (.inl w) e ↔ e.1.val = 0 ∧ e.2 = w := by
  change Sum.inl w ∈ s(S.inputEnd e, S.outputEnd e) ↔ _
  rw [Sym2.mem_iff]
  have hzero : e.1.val = 0 → S.inputEnd e = .inl e.2 := by
    intro h
    unfold inputEnd
    split
    · rfl
    · contradiction
  constructor
  · rintro (h | h)
    · have hh := congrArg S.level h
      rw [S.level_inputEnd] at hh
      change 0 = e.1.val at hh
      rw [hzero hh.symm] at h
      exact ⟨hh.symm, (Sum.inl.inj h).symm⟩
    · have hh := congrArg S.level h
      rw [S.level_outputEnd] at hh
      change 0 = e.1.val + 1 at hh
      omega
  · rintro ⟨he, rfl⟩
    exact Or.inl (hzero he).symm

/-- The last segment of a wire is the only one incident to its output. -/
theorem graph_inc_output_iff (w : Fin n) (e : S.Edge) :
    S.graph.Inc (.inr (.inr w)) e ↔ e.1.val = S.schedule.length ∧ e.2 = w := by
  change Sum.inr (Sum.inr w) ∈ s(S.inputEnd e, S.outputEnd e) ↔ _
  rw [Sym2.mem_iff]
  have hlast : e.1.val = S.schedule.length → S.outputEnd e = .inr (.inr e.2) := by
    intro hl
    unfold outputEnd
    split
    · omega
    · rfl
  constructor
  · rintro (h | h)
    · have hh := congrArg S.level h
      rw [S.level_inputEnd] at hh
      change S.schedule.length + 1 = e.1.val at hh
      have := e.1.isLt
      omega
    · have hh := congrArg S.level h
      rw [S.level_outputEnd] at hh
      change S.schedule.length + 1 = e.1.val + 1 at hh
      have he : e.1.val = S.schedule.length := by omega
      rw [hlast he] at h
      exact ⟨he, (Sum.inr.inj (Sum.inr.inj h)).symm⟩
  · rintro ⟨he, rfl⟩
    exact Or.inr (hlast he).symm

/-- Each unattached input endpoint has degree one. -/
theorem graph_degree_input (w : Fin n) : S.graph.degree (.inl w) = 1 := by
  rw [EdgeIndexedMultigraph.degree_eq_ncard_inc]
  have h : {e | S.graph.Inc (.inl w) e} = {(0, w)} := by
    ext e
    rcases e with ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, S.graph_inc_input_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [show i = 0 ↔ i.val = 0 from Fin.ext_iff]
  rw [h, Set.ncard_singleton]

/-- Each unattached output endpoint has degree one. -/
theorem graph_degree_output (w : Fin n) : S.graph.degree (.inr (.inr w)) = 1 := by
  rw [EdgeIndexedMultigraph.degree_eq_ncard_inc]
  have h : {e | S.graph.Inc (.inr (.inr w)) e} = {(Fin.last S.schedule.length, w)} := by
    ext e
    rcases e with ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, S.graph_inc_output_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [show i = Fin.last S.schedule.length ↔ i.val = S.schedule.length from Fin.ext_iff]
  rw [h, Set.ncard_singleton]

end SwitchNetwork

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
