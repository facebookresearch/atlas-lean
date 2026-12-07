/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreePerfectDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreePerfect

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreePerfectDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreePerfectDec, bitDecode_bitEncode]

/-- A vertex with no neighbour is reachable only from itself. -/
private theorem not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hb : ∀ x, ¬ G.Adj b x) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  have key : ∀ q : G.Walk b a, False := fun q => by
    cases q with
    | nil => exact hab rfl
    | cons h _ => exact hb _ h
  exact key p.reverse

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

/-- The triangle with unit weights, terminals `0` and `2`, and budget `1`: the edge `{0, 2}`
joins the terminals. -/
private abbrev tri : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 2], 1)

/-- The edge `{0, 2}` alone joins the triangle's terminals within budget `1`. -/
private theorem tri_feasible : SteinerTreeFeasible tri := by
  refine ⟨[(0, 2, 1)], by decide, by decide, by decide, ?_⟩
  have h02 : (SteinerTree.Graph tri [(0, 2, 1)]).Adj 0 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h02.reachable
  · exact h02.reachable.symm
  · exact .refl _

/-- The triangle's edge list spans the complete graph. -/
private theorem triEdges_top :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Every induced subgraph of a complete graph is complete, so its chromatic number is its clique
number. -/
private theorem tri_isPerfect : IsPerfect (Cslib.Complexity.Karp.edgeGraph 3
    [(0, 1), (1, 2), (0, 2)]) := by
  rw [triEdges_top]
  intro s
  classical
  rw [show (⊤ : SimpleGraph (Fin 3)) = SimpleGraph.completeGraph (Fin 3) from rfl,
    SimpleGraph.induce_top, SimpleGraph.chromaticNumber_top, SimpleGraph.cliqueNum_top,
    Nat.card_eq_fintype_card]

/-- Adjacency in the five-cycle is decidable through its edge list. -/
private instance : DecidableRel (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4),
    (4, 0)]).Adj := fun _ _ =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ _ _).symm

/-- The five-cycle is not perfect: it has no triangle, so its clique number is at most `2`, but
being an odd cycle it has no proper `2`-coloring. -/
private theorem pentagon_not_isPerfect : ¬ IsPerfect (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1,
    2), (2, 3), (3, 4), (4, 0)]) := by
  intro h
  have hclique : (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
      0)]).cliqueNum ≤ 2 := by
    by_contra hc
    obtain ⟨t, ht⟩ :=
        (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
            0)]).exists_isNClique_cliqueNum
    have h3 : 3 ≤ t.card := by
      have := ht.card_eq
      omega
    obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq h3
    have hfree : ∀ u : Finset (Fin 5), u.card = 3 →
        ¬ (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
            0)]).IsClique (u : Set (Fin 5)) := by
      decide
    exact hfree u hcard (ht.isClique.subset (by simpa using hu))
  have hcol : ((Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
      0)]).induce Set.univ).Colorable 2 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h Set.univ]
    exact_mod_cast ((Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
        0)]).cliqueNum_induce_le Set.univ).trans hclique
  obtain ⟨c⟩ := hcol
  have hvalid : ∀ u v : Fin 5, (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4),
      (4, 0)]).Adj u v → c ⟨u, trivial⟩ ≠ c ⟨v, trivial⟩ :=
    fun u v huv => c.valid huv
  have hodd : ∀ f : Fin 5 → Fin 2, ¬ (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 4 ∧
      f 4 ≠ f 0) := by
    decide
  exact hodd (fun v => c ⟨v, trivial⟩) ⟨hvalid 0 1 (by decide), hvalid 1 2 (by decide),
    hvalid 2 3 (by decide), hvalid 3 4 (by decide), hvalid 4 0 (by decide)⟩


/-- The triangle is perfect, and its edge `{0, 2}` joins the terminals within budget `1`:
accepted. -/
example : steinerTreePerfectDec (bitEncode tri) = true := by
  have hw : WellFormed tri := ⟨by unfold SteinerTree.WellFormed; decide, by decide, tri_isPerfect,
      by decide⟩
  simp [steinerTreePerfectDec, bitDecode_bitEncode, hw, tri_feasible]

/-- With all three vertices as terminals, budget `1` keeps one edge and leaves a terminal
apart: the well-formed instance is rejected. -/
example : WellFormed ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 1, 2], 1) : SteinerTreeInstance) ∧
    steinerTreePerfectDec
      (bitEncode ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 1, 2], 1) : SteinerTreeInstance)) =
      false := by
  have hf : ¬ SteinerTreeFeasible
      ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 1, 2], 1) : SteinerTreeInstance) := by
    rintro ⟨T, hT, hw, -, hr⟩
    have h02 := hr 0 (by simp) (by decide) 2 (by simp) (by decide)
    have h01 := hr 0 (by simp) (by decide) 1 (by simp) (by decide)
    have hm : T ∈ ([(0, 1, 1), (1, 2, 1), (0, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists :=
      List.mem_sublists.2 hT
    rw [show ([(0, 1, 1), (1, 2, 1), (0, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists =
      [[], [(0, 1, 1)], [(1, 2, 1)], [(0, 1, 1), (1, 2, 1)], [(0, 2, 1)], [(0, 1, 1), (0, 2, 1)],
        [(1, 2, 1), (0, 2, 1)], [(0, 1, 1), (1, 2, 1), (0, 2, 1)]] from rfl] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_reachable_of_isolated (by decide) (fun x => by
        fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h02
    · exact not_reachable_of_isolated (by decide) (fun x => by
        fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h02
    · exact not_reachable_of_isolated (by decide) (fun x => by
        fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h02.symm
    · exact absurd hw (by decide)
    · exact not_reachable_of_isolated (by decide) (fun x => by
        fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h01
    · exact absurd hw (by decide)
    · exact absurd hw (by decide)
    · exact absurd hw (by decide)
  exact ⟨⟨by unfold SteinerTree.WellFormed; decide, by decide, tri_isPerfect, by decide⟩,
    by simp [steinerTreePerfectDec, bitDecode_bitEncode, hf]⟩

/-- The unit-weight five-cycle with one terminal needs no edge, but it is not perfect:
rejected. -/
example : SteinerTreeFeasible ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, 1)], [0],
    1) :
      SteinerTreeInstance) ∧
    steinerTreePerfectDec (bitEncode ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, 1)],
        [0], 1) :
      SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, 1)], [0], 1) :
      SteinerTreeInstance) := fun h => pentagon_not_isPerfect h.2.2.1
  exact ⟨one_terminal_feasible _ _ _ (by decide),
      by simp [steinerTreePerfectDec, bitDecode_bitEncode, hw]⟩

/-- Edges of weight `2` are malformed, although both edges join the terminals within budget
`4`. -/
example : SteinerTreeFeasible (pathW 2 4) ∧
    steinerTreePerfectDec (bitEncode (pathW 2 4)) = false := by
  have hw : ¬ WellFormed (pathW 2 4) := fun h => absurd (h.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide), by simp [steinerTreePerfectDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible ((1, [], [0], 0) : SteinerTreeInstance) ∧
    steinerTreePerfectDec (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreePerfectDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreePerfectDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreePerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreePerfect
