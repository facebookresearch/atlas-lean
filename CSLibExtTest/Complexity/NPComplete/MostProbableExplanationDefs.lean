/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.MachineLearning.GraphicalModels

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MostProbableExplanationInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MostProbableExplanationInstance) :
    mostProbableExplanationDec (bitEncode i) = true ↔
      WellFormed i ∧ MostProbableExplanationFeasible i := by
  simp [mostProbableExplanationDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MostProbableExplanationInstance)
    (h : ¬ WellFormed i) : mostProbableExplanationDec (bitEncode i) = false := by
  simp [mostProbableExplanationDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : mostProbableExplanationDec [true] = false := by
  have h : bitDecode (α := MostProbableExplanationInstance) [true] = none := rfl
  simp [mostProbableExplanationDec, h]

/-- A table row is a distribution: `d` fractions with positive denominators summing to `1`. -/
example : IsDistribution 2 [(1, 2), (1, 2)] := by norm_num [IsDistribution]

example : ¬ IsDistribution 2 [(1, 2), (1, 3)] := by norm_num [IsDistribution]

/-- The threshold `((p⁺, p⁻), q)` is `(p⁺ - p⁻) / q`. -/
example : threshold (1, [], [], ((3, 1), 4)) = 1 / 2 := by norm_num [threshold]

/-- The network with no nodes. -/
private def b₀ : BayesNet (Fin 1) 0 := ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- With no nodes and no evidence, the empty instantiation has probability `1 > 0`. -/
example : mostProbableExplanationDec (enc (1, [], [], ((0, 0), 1))) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed IsNode IsDistribution; decide, ⟨0⟩, b₀,
    fun k => k.elim0, fun k => k.elim0, ?_⟩
  have h1 : b₀.joint (fun k => k.elim0) = 1 := Chain.joint_zero _ _
  simp [threshold, h1]

/-- One node over `{0, 1}` with no parents: its table is the single row `([], θ)` with
`θ = (1/1, 0/1)`, the point mass at `0`. No evidence, threshold `0`. -/
private abbrev I₁ : MostProbableExplanationInstance :=
  (2, [([], [([], [(1, 1), (0, 1)])])], [], ((0, 0), 1))

/-- The table row is a distribution, and the node has `2 ^ 0 = 1` row for its empty parent
list. -/
private theorem node_I₁ : IsNode 2 0 ([], [([], [(1, 1), (0, 1)])]) := by
  unfold IsNode IsDistribution
  norm_num
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The network with one parentless node whose table is the point mass at `0`. -/
private noncomputable def b₁ : BayesNet (Fin I₁.1) I₁.2.1.length :=
  ⟨fun _ => ∅, fun _ _ => Convexity.StdSimplex.single 0⟩

/-- `b₁` encodes `I₁`: node `0` has no parents, and its table entries are the fractions of the
row, `θ₀ = 1/1` and `θ₁ = 0/1`. -/
private theorem encodes_I₁ : Encodes I₁ b₁ := by
  intro k
  fin_cases k
  refine ⟨fun j => j.elim0, ?_⟩
  intro row hrow y _ v
  have hrow' : row = ([], [(1, 1), (0, 1)]) := by simpa using hrow
  subst hrow'
  fin_cases v <;> simp [b₁, Convexity.StdSimplex.single]

/-- The instantiation `x₀ = 0` has probability `1 > 0`, so `I₁` is accepted. -/
example : mostProbableExplanationDec (enc I₁) = true := by
  refine (accepts_encoding _).2 ⟨?_, ⟨0⟩, b₁, encodes_I₁, fun _ => 0, ?_⟩
  · refine ⟨by decide, fun k hk => ?_, by decide, by decide, by decide⟩
    obtain rfl : k = 0 := by simpa using hk
    exact node_I₁
  · -- the joint is the product of the one table entry, `θ₀ = 1`
    simp only [threshold, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true]
    rw [BayesNet.joint_eq_prod]
    simp [b₁, Convexity.StdSimplex.single]

/-- A second node with parent `0` needs `2 ^ 1 = 2` table rows; with one row it is malformed,
so the instance is rejected. -/
example : mostProbableExplanationDec
    (enc (2, [([], [([], [(1, 1), (0, 1)])]), ([0], [([0], [(1, 1), (0, 1)])])], [],
      ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd (h.2.1 1 (by decide)).2.2.2.1 (by decide)

/-- A zero denominator `q` in the threshold is malformed, so the instance is rejected. -/
example : mostProbableExplanationDec (enc (1, [], [], ((0, 0), 0))) = false :=
  rejects_malformed _ (by unfold WellFormed IsNode IsDistribution; decide)

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
