/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraphRelabeling

/-!
# Connecting a typed turning-cost graph to the bitstring decision problem

A dense labeling of vertices and edge identities, and preservation of turn costs, are sufficient
to move the zero-cost circuit question into the canonical language. The labeling must preserve
parallel edge identities. This lemma is independent of the circuit used to answer the question.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph MetaMathlibExt.BitstringEncoding

/-- A well-formed zero-budget encoding of a graph of positive even degrees at most eight is
accepted exactly when the original graph has a zero-cost Eulerian circuit, provided the encoded
turn costs agree under the supplied relabeling. Positive degree is used to deduce connectedness
from the circuit's coverage of all edges. -/
theorem degreeEightDec_bitEncode_eq_true_iff {V E : Type*} (M : EdgeIndexedMultigraph V E)
    (w : TurningCosts V E) (i : TurningCostInstance) (hi : i.WellFormed)
    (h01 : i.IsZeroOne) (hbound : i.bound = 0)
    (r : Relabeling M (i.multigraph hi.1))
    (hc : ∀ v p, i.costs (r.vertex v) (Sym2.map r.edge p) = w v p)
    (hd : ∀ v, 0 < M.degree v ∧ Even (M.degree v) ∧ M.degree v ≤ 8) :
    zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode i) = true ↔
      ∃ (u : V) (p : M.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w = 0 := by
  classical
  have hdegree (v : Fin i.1) : 0 < (i.multigraph hi.1).degree v ∧
      Even ((i.multigraph hi.1).degree v) ∧ (i.multigraph hi.1).degree v ≤ 8 := by
    obtain ⟨v, rfl⟩ := r.vertex.surjective v
    rw [r.degree_eq]
    exact hd v
  have hmax : i.MaxDegreeLeEight := by
    refine ⟨hi.1, ?_⟩
    rw [EdgeIndexedMultigraph.maxDegree]
    exact Finset.sup_le fun v _ => (hdegree v).2.2
  unfold zeroOneEulerianTurningCostMaxDegreeEightDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨-, -, hj, -, u, p, hp, hz⟩
    have hz' : p.turningCost i.costs = 0 := by
      rw [hbound] at hz
      refine le_antisymm hz (NNRat.coe_le_coe.mp ?_)
      rw [NNRat.coe_zero]
      exact NNRat.coe_nonneg _
    exact (r.exists_zeroCostCircuit_iff w i.costs hc).mpr ⟨u, p, hp, hz'⟩
  · intro h
    obtain ⟨u, p, hp, hz⟩ := (r.exists_zeroCostCircuit_iff w i.costs hc).mp h
    have hinc (v : Fin i.1) : ∃ e, (i.multigraph hi.1).Inc v e := by
      change ({e | (i.multigraph hi.1).Inc v e} : Set _).Nonempty
      exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (hdegree v).1)
    have hconn := connected_of_eulerian_no_isolated hp hinc
    refine ⟨h01, hmax, hi, ⟨hconn, fun v => (hdegree v).2.1⟩, u, p, hp, ?_⟩
    rw [hz, hbound]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
