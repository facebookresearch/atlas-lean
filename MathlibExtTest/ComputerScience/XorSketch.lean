/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.XorSketch
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace MathlibExtTest.ComputerScience.XorSketch

open Cslib.Algorithms.Lean.XorSketch
open MeasureTheory ProbabilityTheory

/-- On the triangle, two distinct edges have distinct names. -/
example : edgeName s((0 : Fin 3), (1 : Fin 3)) ≠ edgeName s((0 : Fin 3), (2 : Fin 3)) := by
  obtain ⟨δ, -, h⟩ := xor_sketch_recovers_cut
  have hInj := (h 3 ⊤).1
  intro hEq
  have e01 : s((0 : Fin 3), (1 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    decide
  have e02 : s((0 : Fin 3), (2 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    decide
  exact absurd (hInj e01 e02 hEq) (by decide)

/-- On four vertices (a power of two), two disjoint edges have distinct names. -/
example : edgeName s((0 : Fin 4), (3 : Fin 4)) ≠ edgeName s((1 : Fin 4), (2 : Fin 4)) := by
  obtain ⟨δ, -, h⟩ := xor_sketch_recovers_cut
  have hInj := (h 4 ⊤).1
  intro hEq
  have e03 : s((0 : Fin 4), (3 : Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    decide
  have e12 : s((1 : Fin 4), (2 : Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    decide
  exact absurd (hInj e03 e12 hEq) (by decide)

/-- Aggregating over `{0, 1}` in the triangle cancels the internal edge: only the two
cut-edge names remain. -/
example : aggregate {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3)),
      s((1 : Fin 3), (2 : Fin 3))} {0, 1}
    = edgeName s((0 : Fin 3), (2 : Fin 3)) ^^^ edgeName s((1 : Fin 3), (2 : Fin 3)) := by
  obtain ⟨δ, -, h⟩ := xor_sketch_recovers_cut
  have hE : ({s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3)),
      s((1 : Fin 3), (2 : Fin 3))} : Finset (Sym2 (Fin 3)))
      ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] <;>
      decide
  have hcut : cutEdges {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3)),
      s((1 : Fin 3), (2 : Fin 3))} {0, 1}
      = {s((0 : Fin 3), (2 : Fin 3)), s((1 : Fin 3), (2 : Fin 3))} := by
    decide
  have hid := ((h 3 ⊤).2.1 _ hE {0, 1}).1
  rw [hcut] at hid
  rw [hid]
  unfold xorSum
  rw [Finset.fold_insert (by decide), Finset.fold_singleton]
  simp

/-- With only two of the triangle's edges present, the cut over `{0, 1}` is the singleton
`{s(0, 2)}`, recovered by the aggregate. -/
example : aggregate {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3))} {0, 1}
    = edgeName s((0 : Fin 3), (2 : Fin 3)) := by
  obtain ⟨δ, -, h⟩ := xor_sketch_recovers_cut
  have hE : ({s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3))} : Finset (Sym2 (Fin 3)))
      ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] <;>
      decide
  have hsingle : cutEdges {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3))} {0, 1}
      = {s((0 : Fin 3), (2 : Fin 3))} := by
    decide
  exact ((h 3 ⊤).2.1 _ hE {0, 1}).2 _ hsingle

/-- Over the product of the level Bernoulli laws on the triangle, some level isolates a
single edge of the two-edge cut over `{0, 1}` with positive probability. -/
example : 0 < (Measure.pi fun j : Fin (Nat.clog 2 (3 * 3) + 1) =>
    setBernoulli (⊤ : SimpleGraph (Fin 3)).edgeSet (levelProbability j.val)).real
    {ω | ∃ (j : Fin (Nat.clog 2 (3 * 3) + 1)) (e : Sym2 (Fin 3)),
      cutEdges (sampledEdges (⊤ : SimpleGraph (Fin 3)).edgeFinset (Function.eval j ω))
          {0, 1} = {e} ∧
      aggregate (sampledEdges (⊤ : SimpleGraph (Fin 3)).edgeFinset (Function.eval j ω))
          {0, 1} = edgeName e} := by
  obtain ⟨δ, hδpos, h⟩ := xor_sketch_recovers_cut
  have hkept : ∀ j : Fin (Nat.clog 2 (3 * 3) + 1),
      IsSetBernoulli (Function.eval j) (⊤ : SimpleGraph (Fin 3)).edgeSet
        (levelProbability j.val)
        (Measure.pi fun j => setBernoulli (⊤ : SimpleGraph (Fin 3)).edgeSet
          (levelProbability j.val)) := by
    intro j
    exact ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hcut : (cutEdges (⊤ : SimpleGraph (Fin 3)).edgeFinset {0, 1}).Nonempty := by
    refine ⟨s((0 : Fin 3), (2 : Fin 3)), ?_⟩
    rw [cutEdges, Finset.mem_filter]
    constructor
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      decide
    · rw [Sym2.toFinset_mk_eq]
      decide
  have hle := (h 3 ⊤).2.2 (Fin (Nat.clog 2 (3 * 3) + 1) → Set (Sym2 (Fin 3)))
    (Measure.pi fun j => setBernoulli (⊤ : SimpleGraph (Fin 3)).edgeSet
      (levelProbability j.val))
    Function.eval hkept {0, 1} hcut
  linarith [hle, hδpos]

end MathlibExtTest.ComputerScience.XorSketch

end
