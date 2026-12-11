/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntegrityPreservingCutInstance) :
    integrityPreservingCutDec (bitEncode i) = true ↔ WellFormed i ∧
        IntegrityPreservingCutFeasible i := by
  simp [integrityPreservingCutDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : IntegrityPreservingCutInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A single vertex induces a connected graph. -/
private theorem connected_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.induce ((({v} : Finset (Fin n)) : Set (Fin n)))).Connected :=
  (SimpleGraph.connected_iff _).2 ⟨fun a b => by
    have ha := a.2
    have hb := b.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rw [Subtype.ext (ha.trans hb.symm)], ⟨⟨v, by simp⟩⟩⟩

/-- One edge, with `0` required on the first side and `1` on the second. -/
private abbrev edge : IntegrityPreservingCutInstance := (2, [(0, 1)], [0], [1])

/-- The sides `{0}` and `{1}` are single vertices, hence connected: the decision problem
accepts. -/
example : integrityPreservingCutDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hf : IntegrityPreservingCutFeasible edge := by
    refine ⟨{0}, fun v hv => ?_, fun v hv => ?_, connected_singleton _ _, ?_⟩
    · fin_cases v <;> simp_all
    · fin_cases v <;> simp_all
    · rw [hc]
      exact connected_singleton _ _
  simp [integrityPreservingCutDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` with `0, 2` required on the first side and `1` on the second. -/
private abbrev path : IntegrityPreservingCutInstance := (3, [(0, 1), (1, 2)], [0, 2], [1])

/-- The first side must contain `0` and `2` but not `1`, and `0, 2` are not joined without `1`:
the decision problem rejects. -/
example : WellFormed path ∧ integrityPreservingCutDec (bitEncode path) = false := by
  have hf : ¬ IntegrityPreservingCutFeasible path := by
    rintro ⟨V, h1, h2, hc, -⟩
    have h0 : (0 : Fin 3) ∈ V := h1 0 (by decide)
    have h2' : (2 : Fin 3) ∈ V := h1 2 (by decide)
    have h1' : (1 : Fin 3) ∉ V := h2 1 (by decide)
    obtain ⟨p⟩ := hc.preconnected ⟨0, h0⟩ ⟨2, h2'⟩
    cases p with
    | @cons _ w _ ha _ =>
      have hadj : (Graph path).Adj 0 w.1 := ha
      have key : ∀ x : Fin 3, (Graph path).Adj 0 x → x = 1 := by
        intro x hx
        rw [graph_adj] at hx
        fin_cases x <;> simp_all
      exact h1' (key _ hadj ▸ w.2)
  exact ⟨by unfold WellFormed; decide, by simp [integrityPreservingCutDec, bitDecode_bitEncode, hf]⟩

/-- With one vertex, one side is empty, and the empty graph is not connected: the decision problem
rejects. -/
example : WellFormed ((1, [], [], []) : IntegrityPreservingCutInstance) ∧
    integrityPreservingCutDec (bitEncode ((1, [], [],
        []) : IntegrityPreservingCutInstance)) = false := by
  have hf : ¬ IntegrityPreservingCutFeasible ((1, [], [],
      []) : IntegrityPreservingCutInstance) := by
    rintro ⟨V, -, -, h₁, h₂⟩
    obtain ⟨⟨a, ha⟩⟩ := h₁.nonempty
    obtain ⟨⟨b, hb⟩⟩ := h₂.nonempty
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at ha hb
    exact hb (Subsingleton.elim a b ▸ ha)
  exact ⟨by unfold WellFormed; decide, by simp [integrityPreservingCutDec, bitDecode_bitEncode, hf]⟩

/-- A required vertex `5` outside the graph is malformed, though the cut `{0}`, `{1}` works: the
decision problem rejects it. -/
example : IntegrityPreservingCutFeasible ((2, [(0, 1)], [0, 5],
    [1]) : IntegrityPreservingCutInstance) ∧
    integrityPreservingCutDec (bitEncode ((2, [(0, 1)], [0, 5],
        [1]) : IntegrityPreservingCutInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], [0, 5], [1]) : IntegrityPreservingCutInstance) :=
      by unfold WellFormed; decide
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine ⟨⟨{0}, fun v hv => ?_, fun v hv => ?_, connected_singleton _ _, ?_⟩,
    by simp [integrityPreservingCutDec, bitDecode_bitEncode, hw]⟩
  · fin_cases v <;> simp_all
  · fin_cases v <;> simp_all
  · rw [hc]
    exact connected_singleton _ _

/-- A vertex required on both sides is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], [0], [0]) : IntegrityPreservingCutInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : integrityPreservingCutDec [true] = false := by
  have h : bitDecode (α := IntegrityPreservingCutInstance) [true] = none := rfl
  simp [integrityPreservingCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut
