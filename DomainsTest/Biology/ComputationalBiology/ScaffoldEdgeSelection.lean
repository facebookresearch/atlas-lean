/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection

/-! # Long-contig scaffold edge selection -/

open Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection
open Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
open Domains.Biology.ComputationalBiology.ScaffoldingCount
open Finset SimpleGraph

namespace DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeSelection

/-- The long-contig cutoff is strict: `381 > 300 + 4 · 20`, while equality at `380` fails. -/
example : IsLong 300 20 381 ∧ ¬IsLong 300 20 380 := by
  norm_num [IsLong]

private def contigLength : Fin 2 → ℕ := ![1000, 1000]

private def singleLink : LinkObservation contigLength where
  first := ((0 : Fin 2), true)
  second := ((1 : Fin 2), false)
  differentContigs := by decide
  readLength := 1
  readLength_pos := by decide
  readLength_le_first := by decide
  readLength_le_second := by decide
  gap := 100
  pairCount := 0
  firstPositions := Fin.elim0
  secondPositions := Fin.elim0

private def singleLinkGraph : ScaffoldLinkGraph 2 where
  contigLength := contigLength
  edgeCount := 1
  link := fun _ => singleLink
  edge_injective := fun i j _ => Subsingleton.elim i j

private def onlyEdge : Fin singleLinkGraph.edgeCount :=
  ⟨0, by simp [singleLinkGraph]⟩

private theorem eq_onlyEdge (i : Fin singleLinkGraph.edgeCount) : i = onlyEdge := by
  apply Fin.ext
  have hi := i.isLt
  simp [singleLinkGraph] at hi
  simp [onlyEdge]
  omega

private theorem sigma_pos : (0 : ℝ) < 20 := by norm_num

/-- The observation's feasible score lengths are the actual two contig lengths. -/
example : singleLink.lengths.read = 1 ∧ singleLink.lengths.short = 1000 ∧
    singleLink.lengths.long = 1000 := by
  decide

/-- A recorded edge with no supporting read pairs uses the existing `linkScore` small-sample
convention and scores zero. -/
private theorem singleLink_score_zero : singleLink.score 300 20 sigma_pos = 0 := by
  simp [LinkObservation.score, linkScore, singleLink]

/-- Both length-1000 endpoints are eligible for a library with `(μ,σ)=(300,20)`. -/
example : singleLinkGraph.IsEligible 300 20 onlyEdge := by
  change IsLong 300 20 1000 ∧ IsLong 300 20 1000
  norm_num [IsLong]

private theorem singleLink_runnerUp_zero :
    singleLinkGraph.runnerUpScore 300 20 sigma_pos onlyEdge = 0 := by
  have hset : singleLinkGraph.competingScores 300 20 sigma_pos onlyEdge = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w
    rintro ⟨j, -, hji, -, -⟩
    exact hji (eq_onlyEdge j)
  simp [ScaffoldLinkGraph.runnerUpScore, hset]

private theorem singleLink_not_retained :
    ¬singleLinkGraph.IsRetained 300 20 sigma_pos onlyEdge := by
  intro h
  have := h.2.1
  simp [ScaffoldLinkGraph.score, singleLinkGraph, singleLink_score_zero] at this

/-- The inequality direction is runner-up over candidate: `1.9 / 2 = 0.95 > 0.9`
forces abstention. -/
example {n : ℕ} (G : ScaffoldLinkGraph n) (μ σ : ℝ) (hσ : 0 < σ)
    (i : Fin G.edgeCount) (hscore : G.score μ σ hσ i = 2)
    (hrunner : G.runnerUpScore μ σ hσ i = 19 / 10) :
    ¬G.IsRetained μ σ hσ i := by
  apply G.not_isRetained_of_nine_tenths_lt_ratio μ σ hσ i
  rw [hrunner, hscore]
  norm_num

/-- A three-edge theorem fixture. Its score equalities are premises about the exact
`LinkObservation.score` projection, not replacement weights: the best edge and a lower-scoring
competitor share one end, while the third edge is disjoint. -/
private structure ThreeEdgeFixture where
  /-- The concrete finite graph under test. -/
  graph : ScaffoldLinkGraph 4
  /-- The unique winner at the conflicting endpoint. -/
  best : Fin graph.edgeCount
  /-- A lower-scoring edge sharing an endpoint with `best`. -/
  close : Fin graph.edgeCount
  /-- A disjoint edge that is also retained. -/
  other : Fin graph.edgeCount
  edgeCount_eq : graph.edgeCount = 3
  best_ne_close : best ≠ close
  best_edge : (graph.link best).edge =
    s(((0 : Fin 4), true), ((1 : Fin 4), false))
  close_edge : (graph.link close).edge =
    s(((0 : Fin 4), true), ((2 : Fin 4), false))
  other_edge : (graph.link other).edge =
    s(((2 : Fin 4), true), ((3 : Fin 4), false))
  best_eligible : graph.IsEligible 300 20 best
  close_eligible : graph.IsEligible 300 20 close
  other_eligible : graph.IsEligible 300 20 other
  best_score : graph.score 300 20 sigma_pos best = 2
  close_score : graph.score 300 20 sigma_pos close = 3 / 2
  other_score : graph.score 300 20 sigma_pos other = 2
  best_runnerUp : graph.runnerUpScore 300 20 sigma_pos best = 3 / 2
  close_runnerUp : graph.runnerUpScore 300 20 sigma_pos close = 2
  other_runnerUp : graph.runnerUpScore 300 20 sigma_pos other = 0

private theorem threeEdge_best_retained (F : ThreeEdgeFixture) :
    F.graph.IsRetained 300 20 sigma_pos F.best := by
  refine ⟨F.best_eligible, ?_, ?_⟩
  · rw [F.best_score]
    norm_num
  · rw [F.best_runnerUp, F.best_score]
    norm_num

private theorem threeEdge_close_not_retained (F : ThreeEdgeFixture) :
    ¬F.graph.IsRetained 300 20 sigma_pos F.close := by
  apply F.graph.not_isRetained_of_nine_tenths_lt_ratio 300 20 sigma_pos F.close
  rw [F.close_runnerUp, F.close_score]
  norm_num

private theorem threeEdge_other_retained (F : ThreeEdgeFixture) :
    F.graph.IsRetained 300 20 sigma_pos F.other := by
  refine ⟨F.other_eligible, ?_, ?_⟩
  · rw [F.other_score]
    norm_num
  · rw [F.other_runnerUp, F.other_score]
    norm_num

private theorem threeEdge_best_close_share (F : ThreeEdgeFixture) :
    F.graph.ShareEnd F.best F.close := by
  refine ⟨((0 : Fin 4), true), ?_, ?_⟩
  · rw [F.best_edge]
    simp
  · rw [F.close_edge]
    simp

private theorem threeEdge_best_close_ne (F : ThreeEdgeFixture) :
    (F.graph.link F.best).edge ≠ (F.graph.link F.close).edge := by
  rw [F.best_edge, F.close_edge]
  decide

private theorem threeEdge_best_other_ne (F : ThreeEdgeFixture) :
    (F.graph.link F.best).edge ≠ (F.graph.link F.other).edge := by
  rw [F.best_edge, F.other_edge]
  decide

private theorem mem_retained_of_isRetained {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) {i : Fin G.edgeCount} (hi : G.IsRetained μ σ hσ i) :
    (G.link i).edge ∈ G.retainedEdges μ σ hσ := by
  classical
  rw [ScaffoldLinkGraph.retainedEdges, Finset.mem_image]
  exact ⟨i, by simpa [ScaffoldLinkGraph.retainedIndices] using hi, rfl⟩

/-- The best of the two conflicting edges is retained and is strictly stronger than its
competitor; the concrete edges really share an endpoint and are distinct. -/
example (F : ThreeEdgeFixture) :
    F.graph.IsRetained 300 20 sigma_pos F.best ∧
      F.graph.ShareEnd F.best F.close ∧
      (F.graph.link F.best).edge ≠ (F.graph.link F.close).edge ∧
      F.graph.score 300 20 sigma_pos F.close < F.graph.score 300 20 sigma_pos F.best := by
  refine ⟨threeEdge_best_retained F, threeEdge_best_close_share F,
    threeEdge_best_close_ne F, ?_⟩
  exact F.graph.score_lt_of_competes_with_retained 300 20 sigma_pos
    (threeEdge_best_retained F) F.close_eligible F.best_ne_close.symm
    (threeEdge_best_close_share F)

/-- The losing edge at the conflicting endpoint abstains because best/loser exceeds `0.9`. -/
example (F : ThreeEdgeFixture) :
    ¬F.graph.IsRetained 300 20 sigma_pos F.close :=
  threeEdge_close_not_retained F

/-- The retained winner and the disjoint retained edge satisfy the matching conclusion. -/
example (F : ThreeEdgeFixture) :
    ∀ x ∈ (F.graph.link F.best).edge, x ∉ (F.graph.link F.other).edge :=
  F.graph.retainedEdges_matching 300 20 sigma_pos
    (mem_retained_of_isRetained F.graph 300 20 sigma_pos (threeEdge_best_retained F))
    (mem_retained_of_isRetained F.graph 300 20 sigma_pos (threeEdge_other_retained F))
    (threeEdge_best_other_ne F)

/-- For a consistent genome graph the retained set is nonempty and every resulting component has
exactly two telomeres, the simple-path certificate. -/
example (F : ThreeEdgeFixture)
    (hacyclic : (genomeGraph (F.graph.retainedEdges 300 20 sigma_pos)).IsAcyclic) :
    (F.graph.retainedEdges 300 20 sigma_pos).Nonempty ∧
      ∀ x, #{y | IsTelomere (F.graph.retainedEdges 300 20 sigma_pos) y ∧
        (genomeGraph (F.graph.retainedEdges 300 20 sigma_pos)).Reachable x y} = 2 := by
  refine ⟨⟨(F.graph.link F.best).edge,
    mem_retained_of_isRetained F.graph 300 20 sigma_pos (threeEdge_best_retained F)⟩, ?_⟩
  intro x
  exact F.graph.retained_components_are_paths 300 20 sigma_pos hacyclic x

/-- The three-edge pass charges exactly `5 · 3 = 15` high-level operations. -/
example (F : ThreeEdgeFixture) :
    (F.graph.selectionPass 300 20 sigma_pos
      (fun i => F.graph.runnerUpScore 300 20 sigma_pos i)).time = 15 := by
  have h := F.graph.selectionPass_spec 300 20 sigma_pos
    (fun i => F.graph.runnerUpScore 300 20 sigma_pos i) (fun _ => rfl)
  rw [h]
  change 5 * F.graph.edgeCount = 15
  rw [F.edgeCount_eq]

private theorem stored_runnerUp_zero :
    ∀ i, (fun _ : Fin singleLinkGraph.edgeCount => (0 : ℝ)) i =
      singleLinkGraph.runnerUpScore 300 20 sigma_pos i := by
  intro i
  rw [eq_onlyEdge i]
  exact singleLink_runnerUp_zero.symm

/-- The concrete one-edge selection pass returns one abstention and charges exactly five
operations. -/
example : singleLinkGraph.selectionPass 300 20 sigma_pos (fun _ => 0) = ⟨[none], 5⟩ := by
  rw [singleLinkGraph.selectionPass_spec 300 20 sigma_pos (fun _ => 0) stored_runnerUp_zero]
  have hnone : ∀ i, ¬singleLinkGraph.IsRetained 300 20 sigma_pos i := by
    intro i
    rw [eq_onlyEdge i]
    exact singleLink_not_retained
  simp only [hnone, ↓reduceIte]
  simp [singleLinkGraph]

private theorem retainedEdges_eq_empty :
    singleLinkGraph.retainedEdges 300 20 sigma_pos = ∅ := by
  ext e
  simp only [ScaffoldLinkGraph.retainedEdges, Finset.mem_image, Finset.notMem_empty,
    iff_false]
  rintro ⟨i, hi, -⟩
  have hret : singleLinkGraph.IsRetained 300 20 sigma_pos i := by
    simpa [ScaffoldLinkGraph.retainedIndices] using hi
  rw [eq_onlyEdge i] at hret
  exact singleLink_not_retained hret

/-- With no retained adjacency, the one-contig-edge components remain linear and have two
telomeres, exercising the `ScaffoldingCount.Admissible.card_reachable` integration. -/
example :
    #{y | IsTelomere (singleLinkGraph.retainedEdges 300 20 sigma_pos) y ∧
      (genomeGraph (singleLinkGraph.retainedEdges 300 20 sigma_pos)).Reachable
        ((0 : Fin 2), false) y} = 2 := by
  have hacyclic :
      (genomeGraph (singleLinkGraph.retainedEdges 300 20 sigma_pos)).IsAcyclic := by
    rw [retainedEdges_eq_empty, genomeGraph_empty]
    exact isAcyclic_contigGraph 2
  exact singleLinkGraph.retained_components_are_paths 300 20 sigma_pos hacyclic
    ((0 : Fin 2), false)

end DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeSelection
