/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection

/-! # Long-contig scaffold edge selection -/

open Batteries Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection
open Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
open Domains.Biology.ComputationalBiology.ScaffoldingCount
open Finset Set SimpleGraph

namespace DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeSelection

private def library : PairedReadLibrary where
  readLength := 1
  readLength_pos := by decide
  mean := 300
  stdDev := 20
  stdDev_pos := by norm_num

/-- The long-contig cutoff is strict: `381 > 300 + 4 · 20`, while equality at `380` fails. -/
example : IsLong library 381 ∧ ¬IsLong library 380 := by
  norm_num [IsLong, library]

private def contigLength : Fin 4 → ℕ := ![1000, 1000, 1000, 1000]

private def observation (a b : Fin 4) (ha : a ≠ b) (sa sb : Bool) : LinkObservation 4 where
  first := (a, sa)
  second := (b, sb)
  differentContigs := ha
  gap := 100
  pairCount := 1
  pairCount_pos := by decide
  firstPositions := fun _ => 0
  secondPositions := fun _ => 0

private def bestLink : LinkObservation 4 :=
  observation 0 1 (by decide) true false

private def closeLink : LinkObservation 4 :=
  observation 0 2 (by decide) true false

private def otherLink : LinkObservation 4 :=
  observation 2 3 (by decide) true false

private abbrev threeEdgeGraph : ScaffoldLinkGraph 4 where
  library := library
  contigLength := contigLength
  readLength_fits := by
    intro i
    fin_cases i <;> decide
  edgeCount := 3
  link := ![bestLink, closeLink, otherLink]
  edge_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [bestLink, closeLink, otherLink, observation, LinkObservation.edge] at h ⊢

private abbrev best : Fin threeEdgeGraph.edgeCount := 0
private abbrev close : Fin threeEdgeGraph.edgeCount := 1
private abbrev other : Fin threeEdgeGraph.edgeCount := 2

private abbrev sharedEnd : ContigEnd 4 := ((0 : Fin 4), true)

private noncomputable def clearWeight : Fin threeEdgeGraph.edgeCount → ℝ :=
  ![2, 3 / 2, 2]

private noncomputable def nearTieWeight : Fin threeEdgeGraph.edgeCount → ℝ :=
  ![2, 19 / 10, 2]

private theorem all_eligible (i : Fin threeEdgeGraph.edgeCount) :
    threeEdgeGraph.IsEligible i := by
  fin_cases i <;>
    norm_num [ScaffoldLinkGraph.IsEligible, IsLong, threeEdgeGraph,
      bestLink, closeLink, otherLink, observation, library, contigLength]

/-- The graph stores one read length at library level, and each exact score is the existing
`linkScore` applied with that shared library. -/
example (i : Fin threeEdgeGraph.edgeCount) :
    (threeEdgeGraph.edgeLengths i).read = library.readLength ∧
      threeEdgeGraph.score i =
        linkScore (threeEdgeGraph.edgeLengths i) library.mean library.variance
          (threeEdgeGraph.link i).gap (threeEdgeGraph.link i).firstPositions
          (threeEdgeGraph.link i).secondPositions := by
  exact ⟨rfl, rfl⟩

/-- One supporting pair is positive but still follows `linkScore`'s fewer-than-two convention. -/
example (i : Fin threeEdgeGraph.edgeCount) : threeEdgeGraph.score i = 0 := by
  fin_cases i <;>
    simp [ScaffoldLinkGraph.score, linkScore, threeEdgeGraph, bestLink,
      closeLink, otherLink, observation]

private theorem best_incident :
    sharedEnd ∈ (threeEdgeGraph.link best).edge := by
  simp [sharedEnd, best, bestLink, observation, LinkObservation.edge]

private theorem close_incident :
    sharedEnd ∈ (threeEdgeGraph.link close).edge := by
  simp [sharedEnd, close, closeLink, observation, LinkObservation.edge]

private theorem best_close_share : threeEdgeGraph.ShareEnd best close :=
  ⟨sharedEnd, best_incident, close_incident⟩

private theorem best_other_do_not_share : ¬threeEdgeGraph.ShareEnd best other := by
  rintro ⟨x, hx, hy⟩
  simp [best, other, bestLink, otherLink, observation,
    LinkObservation.edge] at hx hy
  rcases hx with rfl | rfl <;> simp_all

private theorem close_other_do_not_share : ¬threeEdgeGraph.ShareEnd close other := by
  rintro ⟨x, hx, hy⟩
  simp [close, other, closeLink, otherLink, observation,
    LinkObservation.edge] at hx hy
  rcases hx with rfl | rfl <;> simp_all

private theorem competingWeights_best
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.competingWeights weight best = {weight close} := by
  ext w
  constructor
  · rintro ⟨j, -, hne, hshare, rfl⟩
    fin_cases j
    · exact (hne rfl).elim
    · simp
    · exact (best_other_do_not_share hshare).elim
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact ⟨close, all_eligible close, by decide, best_close_share, rfl⟩

private theorem competingWeights_close
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.competingWeights weight close = {weight best} := by
  ext w
  constructor
  · rintro ⟨j, -, hne, hshare, rfl⟩
    fin_cases j
    · simp
    · exact (hne rfl).elim
    · exact (close_other_do_not_share hshare).elim
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact ⟨best, all_eligible best, by decide,
      ⟨sharedEnd, close_incident, best_incident⟩, rfl⟩

private theorem competingWeights_other
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.competingWeights weight other = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w
  rintro ⟨j, -, hne, hshare, -⟩
  fin_cases j
  · exact best_other_do_not_share ⟨hshare.choose, hshare.choose_spec.2,
      hshare.choose_spec.1⟩
  · exact close_other_do_not_share ⟨hshare.choose, hshare.choose_spec.2,
      hshare.choose_spec.1⟩
  · exact hne rfl

private theorem runnerUp_best
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.runnerUpWeight weight best = weight close := by
  rw [ScaffoldLinkGraph.runnerUpWeight, competingWeights_best]
  simp

private theorem runnerUp_close
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.runnerUpWeight weight close = weight best := by
  rw [ScaffoldLinkGraph.runnerUpWeight, competingWeights_close]
  simp

private theorem runnerUp_other
    (weight : Fin threeEdgeGraph.edgeCount → ℝ) :
    threeEdgeGraph.runnerUpWeight weight other = 0 := by
  rw [ScaffoldLinkGraph.runnerUpWeight, competingWeights_other]
  simp

private theorem clear_best_selected : threeEdgeGraph.IsSelected clearWeight best := by
  refine ⟨all_eligible best, ?_, ?_⟩
  · norm_num [clearWeight, best]
  · rw [runnerUp_best]
    norm_num [clearWeight, best, close]

private theorem clear_close_not_selected :
    ¬threeEdgeGraph.IsSelected clearWeight close := by
  apply threeEdgeGraph.not_isSelected_of_nine_tenths_lt_ratio clearWeight close
  rw [runnerUp_close]
  norm_num [clearWeight, best, close]

private theorem clear_other_selected : threeEdgeGraph.IsSelected clearWeight other := by
  refine ⟨all_eligible other, ?_, ?_⟩
  · norm_num [clearWeight, other]
  · rw [runnerUp_other]
    norm_num [clearWeight, other]

/-- With a clear `3/2` runner-up against weight `2`, the unique best edge is retained. -/
example : threeEdgeGraph.IsSelected clearWeight best ∧
    ¬threeEdgeGraph.IsSelected clearWeight close :=
  ⟨clear_best_selected, clear_close_not_selected⟩

private theorem nearTie_highestTwo :
    threeEdgeGraph.HighestTwoAtEnd nearTieWeight sharedEnd best close where
  best_eligible := all_eligible best
  second_eligible := all_eligible close
  best_ne_second := by decide
  best_incident := best_incident
  second_incident := close_incident
  best_is_highest := by
    intro i _ _
    fin_cases i <;> norm_num [nearTieWeight, best, close, other]
  second_is_highest_other := by
    intro i _ hne hi
    fin_cases i
    · exact (hne rfl).elim
    · norm_num [nearTieWeight, close]
    · exfalso
      exact best_other_do_not_share ⟨sharedEnd, best_incident, hi⟩

/-- When the second/highest ratio is `1.9/2 = 0.95`, no edge at the shared end is selected. -/
example : ∀ i, sharedEnd ∈ (threeEdgeGraph.link i).edge →
    ¬threeEdgeGraph.IsSelected nearTieWeight i := by
  apply threeEdgeGraph.no_selection_at_end_of_close_highestTwo nearTieWeight
    nearTie_highestTwo
  · norm_num [nearTieWeight, best]
  · norm_num [nearTieWeight, best, close]

private theorem clear_selectedEdges :
    threeEdgeGraph.selectedEdges clearWeight =
      {(threeEdgeGraph.link best).edge, (threeEdgeGraph.link other).edge} := by
  ext e
  constructor
  · intro he
    rw [ScaffoldLinkGraph.selectedEdges, Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hs : threeEdgeGraph.IsSelected clearWeight i := by
      simpa [ScaffoldLinkGraph.selectedIndices] using hi
    fin_cases i
    · simp [best, threeEdgeGraph]
    · exact (clear_close_not_selected hs).elim
    · simp [other, threeEdgeGraph]
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact threeEdgeGraph.edge_mem_selectedEdges_of_isSelected clearWeight
        clear_best_selected
    · exact threeEdgeGraph.edge_mem_selectedEdges_of_isSelected clearWeight
        clear_other_selected

/-- The two concretely selected edges are nonempty and form a matching. -/
example : (threeEdgeGraph.selectedEdges clearWeight).Nonempty ∧
    ∀ e ∈ threeEdgeGraph.selectedEdges clearWeight,
      ∀ f ∈ threeEdgeGraph.selectedEdges clearWeight, e ≠ f →
        ∀ x ∈ e, x ∉ f := by
  refine ⟨⟨(threeEdgeGraph.link best).edge,
    threeEdgeGraph.edge_mem_selectedEdges_of_isSelected clearWeight
      clear_best_selected⟩, ?_⟩
  intro e he f hf hne x hxe
  exact threeEdgeGraph.selectedEdges_matching clearWeight he hf hne x hxe

private theorem contigGraph_reachable_fst {x y : ContigEnd 4}
    (h : (contigGraph 4).Reachable x y) : x.1 = y.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail h hadj ih => exact ih.trans (contigGraph_adj.mp hadj).1

private def firstComponentLabel (x : ContigEnd 4) : ℕ :=
  if x.1 = 0 ∨ x.1 = 1 then 0 else x.1.val

private theorem firstComponentLabel_eq_of_adj {x y : ContigEnd 4}
    (h : (genomeGraph {(threeEdgeGraph.link best).edge}).Adj x y) :
    firstComponentLabel x = firstComponentLabel y := by
  rw [genomeGraph_adj] at h
  rcases h with h | ⟨h, -⟩
  · simp [firstComponentLabel, h.1]
  · simp [best, bestLink, observation, LinkObservation.edge] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem firstComponentLabel_eq_of_reachable {x y : ContigEnd 4}
    (h : (genomeGraph {(threeEdgeGraph.link best).edge}).Reachable x y) :
    firstComponentLabel x = firstComponentLabel y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail h hadj ih => exact ih.trans (firstComponentLabel_eq_of_adj hadj)

private theorem clear_selected_admissible :
    Admissible (threeEdgeGraph.selectedEdges clearWeight) := by
  have h0 : Admissible (∅ : Finset (Sym2 (ContigEnd 4))) := by
    refine ⟨by simp, by simp, ?_⟩
    rw [genomeGraph_empty]
    exact isAcyclic_contigGraph 4
  have hfirstNotReachable :
      ¬(genomeGraph (∅ : Finset (Sym2 (ContigEnd 4)))).Reachable
        (threeEdgeGraph.link best).first (threeEdgeGraph.link best).second := by
    rw [genomeGraph_empty]
    intro h
    have hfst := contigGraph_reachable_fst h
    norm_num [best, threeEdgeGraph, bestLink, observation] at hfst
  have h1 := (h0.insert (by simp [IsTelomere]) (by simp [IsTelomere])
    hfirstNotReachable).1
  have hotherNotReachable :
      ¬(genomeGraph {(threeEdgeGraph.link best).edge}).Reachable
        (threeEdgeGraph.link other).first (threeEdgeGraph.link other).second := by
    intro h
    have hlabel := firstComponentLabel_eq_of_reachable h
    norm_num [firstComponentLabel, other, threeEdgeGraph, otherLink,
      observation] at hlabel
  have h2 := (h1.insert (by
      intro y hy
      simp [best, other, bestLink, otherLink, observation] at hy)
    (by
      intro y hy
      simp [best, other, bestLink, otherLink, observation] at hy)
    hotherNotReachable).1
  rw [clear_selectedEdges]
  change Admissible {bestLink.edge, otherLink.edge}
  change Admissible {otherLink.edge, bestLink.edge} at h2
  have hset : ({otherLink.edge, bestLink.edge} : Finset (Sym2 (ContigEnd 4))) =
      {bestLink.edge, otherLink.edge} := by
    ext e
    simp [or_comm]
  exact hset ▸ h2

/-- The concrete retained graph is acyclic by two applications of `Admissible.insert`; no
acyclicity premise is assumed. Every component therefore has exactly two telomeres. -/
example : (genomeGraph (threeEdgeGraph.selectedEdges clearWeight)).IsAcyclic ∧
    ∀ x, #{y | IsTelomere (threeEdgeGraph.selectedEdges clearWeight) y ∧
      (genomeGraph (threeEdgeGraph.selectedEdges clearWeight)).Reachable x y} = 2 := by
  exact ⟨clear_selected_admissible.acyclic,
    threeEdgeGraph.selected_component_telomeres clearWeight
      clear_selected_admissible.acyclic⟩

/-- The actual component traversal sees four internal contig edges and two selected adjacencies.
Its FIND-SET count is exactly twice those six edges, and every recorded call count is at most 12. -/
example :
    (componentEdgeList (threeEdgeGraph.selectedEdges clearWeight)).length = 6 ∧
      (componentTraversal (threeEdgeGraph.selectedEdges clearWeight)).time.1 ≤ 12 ∧
      (componentTraversal (threeEdgeGraph.selectedEdges clearWeight)).time.2.1 = 12 ∧
      (componentTraversal (threeEdgeGraph.selectedEdges clearWeight)).time.2.2 ≤ 12 := by
  have h := componentTraversal_spec (threeEdgeGraph.selectedEdges clearWeight)
    (threeEdgeGraph.selectedEdges_ne_fst clearWeight)
  rw [clear_selectedEdges] at h ⊢
  have hcard :
      ({(threeEdgeGraph.link best).edge,
        (threeEdgeGraph.link other).edge} : Finset (Sym2 (ContigEnd 4))).card = 2 := by
    simp [best, other, bestLink, otherLink, observation,
      LinkObservation.edge]
  rw [hcard] at h
  have hlen := h.2.1
  have hcost := h.2.2
  norm_num at hlen hcost ⊢
  exact ⟨hlen, hcost.1, hcost.2.1, hcost.2.2⟩

end DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeSelection
