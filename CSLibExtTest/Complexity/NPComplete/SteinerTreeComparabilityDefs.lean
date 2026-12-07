/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeComparabilityDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeComparabilityDec, bitDecode_bitEncode]

/-- A vertex with no neighbour is reachable only from itself. -/
private theorem not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hb : ∀ x, ¬ G.Adj b x) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  have key : ∀ q : G.Walk b a, False := fun q => by
    cases q with
    | nil => exact hab rfl
    | cons h _ => exact hb _ h
  exact key p.reverse

/-- The path `0 - 1 - 2` with unit weights, terminals `0` and `2`, and budget `K`. -/
private abbrev path (K : ℕ) : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], K)

/-- Both edges of the path join its two terminals at cost `2`. -/
private theorem path_feasible : SteinerTreeFeasible (path 2) := by
  refine ⟨[(0, 1, 1), (1, 2, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
  have h01 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 0 1 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 1 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact .refl _

/-- With budget `1` at most one unit edge is kept, which leaves `0` or `2` isolated. -/
private theorem path_not_feasible : ¬ SteinerTreeFeasible (path 1) := by
  rintro ⟨T, hT, hw, -, hr⟩
  have h := hr 0 (by simp) (by decide) 2 (by simp) (by decide)
  have hm : T ∈ ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists := List.mem_sublists.2 hT
  rw [show ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists =
    [[], [(0, 1, 1)], [(1, 2, 1)], [(0, 1, 1), (1, 2, 1)]] from rfl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h.symm
  · exact absurd hw (by decide)

/-- The path with weight `w` on both edges, terminals `0` and `2`, and budget `K`. -/
private abbrev pathW (w K : ℕ) : SteinerTreeInstance := (3, [(0, 1, w), (1, 2, w)], [0, 2], K)

/-- Both edges of the weighted path join its terminals when the budget covers them. -/
private theorem pathW_feasible (w K : ℕ) (h : w + w ≤ K) : SteinerTreeFeasible (pathW w K) := by
  refine ⟨[(0, 1, w), (1, 2, w)], List.Sublist.refl _, by simpa using h, by simp, ?_⟩
  have h01 : (SteinerTree.Graph (pathW w K) [(0, 1, w), (1, 2, w)]).Adj 0 1 := by
    show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph (pathW w K) [(0, 1, w), (1, 2, w)]).Adj 1 2 := by
    show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact .refl _

/-- A single terminal needs no edge. -/
private theorem one_terminal_feasible (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (K : ℕ) (hn : 0 < n) :
    SteinerTreeFeasible ((n, E, [0], K) : SteinerTreeInstance) := by
  refine ⟨[], List.nil_sublist _, by simp, by simpa using hn, fun a ha _ b hb _ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  subst ha hb
  exact .refl _

/-- With no vertices and no terminals every condition holds vacuously. -/
private theorem empty_feasible (K : ℕ) :
    SteinerTreeFeasible ((0, [], [], K) : SteinerTreeInstance) :=
  ⟨[], List.Sublist.slnil, by simp, by simp, by simp⟩

open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- The path `0 - 1 - 2` is a comparability graph: orient both edges towards `1`. -/
private theorem p3_isComparability :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]) := by
  have hso : IsStrictOrder (Fin 3) fun u v => v = 1 ∧ u ≠ 1 :=
    { irrefl := fun a h => h.2 h.1, trans := fun a b c h₁ h₂ => absurd h₁.1 h₂.2 }
  refine ⟨fun u v => v = 1 ∧ u ≠ 1, hso, fun u v => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0` is not a comparability graph. Two consecutive edges
cannot both point forward, or transitivity would join two vertices at distance two; so the
direction of the edges alternates around the cycle, which has odd length. -/
private theorem c5_not_isComparability :
    ¬ IsComparabilityGraph
      (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) := by
  rintro ⟨r, hr, hadj⟩
  have adj : ∀ u v : Fin 5, r u v ∨ r v u ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) := fun u v => by
    rw [← hadj]
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have e : ∀ u v : Fin 5, ((u : ℕ) + 1) % 5 = v → r u v ∨ r v u := fun u v h =>
    (adj u v).2 (by fin_cases u <;> fin_cases v <;> simp_all)
  have n : ∀ u v : Fin 5, ((u : ℕ) + 2) % 5 = v → ¬ r u v ∧ ¬ r v u := fun u v h => by
    have := (adj u v).not.2 (by fin_cases u <;> fin_cases v <;> simp_all)
    tauto
  have t : ∀ {a b c : Fin 5}, r a b → r b c → r a c := fun h₁ h₂ => hr.trans _ _ _ h₁ h₂
  have e01 := e 0 1 rfl; have e12 := e 1 2 rfl; have e23 := e 2 3 rfl
  have e34 := e 3 4 rfl; have e40 := e 4 0 rfl
  have n02 := n 0 2 rfl; have n13 := n 1 3 rfl; have n24 := n 2 4 rfl
  have n30 := n 3 0 rfl; have n41 := n 4 1 rfl
  rcases e01 with h01 | h10 <;> rcases e12 with h12 | h21 <;> rcases e23 with h23 | h32 <;>
    rcases e34 with h34 | h43 <;> rcases e40 with h40 | h04
  all_goals first
    | exact n02.1 (t h01 h12) | exact n02.2 (t h21 h10) | exact n13.1 (t h12 h23)
    | exact n13.2 (t h32 h21) | exact n24.1 (t h23 h34) | exact n24.2 (t h43 h32)
    | exact n30.1 (t h34 h40) | exact n30.2 (t h04 h43) | exact n41.1 (t h40 h01)
    | exact n41.2 (t h10 h04)


/-- The path's two unit edges join its terminals within budget `2`: accepted. -/
example : steinerTreeComparabilityDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := ⟨by unfold SteinerTree.WellFormed; decide,
      by decide, p3_isComparability, by decide, by decide⟩
  simp [steinerTreeComparabilityDec, bitDecode_bitEncode, hw, path_feasible]

/-- With budget `1` one edge cannot join the terminals: the well-formed instance is rejected. -/
example : WellFormed (path 1) ∧ steinerTreeComparabilityDec (bitEncode (path 1)) = false :=
  ⟨⟨by unfold SteinerTree.WellFormed; decide, by decide, p3_isComparability, by decide, by decide⟩,
      by simp [steinerTreeComparabilityDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The unit-weight 5-cycle with one terminal needs no edge, but it is not a comparability
graph: rejected. -/
example : SteinerTreeFeasible ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, 1)], [0],
    1) :
      SteinerTreeInstance) ∧
    steinerTreeComparabilityDec (bitEncode ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4,
        1)], [0], 1) :
      SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, 1)], [0], 1) :
      SteinerTreeInstance) := fun h => c5_not_isComparability h.2.2.1
  exact ⟨one_terminal_feasible _ _ _ (by decide),
      by simp [steinerTreeComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- Edges of weight `2` are malformed, although both edges join the terminals within budget
`4`. -/
example : SteinerTreeFeasible (pathW 2 4) ∧
    steinerTreeComparabilityDec (bitEncode (pathW 2 4)) = false := by
  have hw : ¬ WellFormed (pathW 2 4) := fun h => absurd (h.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide),
      by simp [steinerTreeComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible ((1, [], [0], 0) : SteinerTreeInstance) ∧
    steinerTreeComparabilityDec (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.2 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreeComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every condition holds vacuously, but an empty graph is malformed. -/
example : SteinerTreeFeasible ((0, [], [], 1) : SteinerTreeInstance) ∧
    steinerTreeComparabilityDec (bitEncode ((0, [], [], 1) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 1) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  exact ⟨empty_feasible 1, by simp [steinerTreeComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeComparabilityDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
