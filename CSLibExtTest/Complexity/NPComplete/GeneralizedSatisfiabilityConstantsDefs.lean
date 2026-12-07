/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstantsDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstants

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GeneralizedSatisfiabilityFixed (Relation Holds IsEquivalentCNF IsAffine)
open Cslib.Logic.LegacyPL

/-- The fixed sequence: the single unary relation `{T}`. -/
private abbrev S : List Relation := [(1, [[true]])]

private theorem accepts_encoding (j : GeneralizedSatisfiabilityConstantsInstance) :
    generalizedSatisfiabilityConstantsDec S (bitEncode j) = true ↔
      WellFormed S j ∧ GeneralizedSatisfiabilityConstantsFeasible S j := by
  simp [generalizedSatisfiabilityConstantsDec, bitDecode_bitEncode]

private theorem rejects_malformed (j : GeneralizedSatisfiabilityConstantsInstance)
    (h : ¬ WellFormed S j) : generalizedSatisfiabilityConstantsDec S (bitEncode j) = false := by
  simp [generalizedSatisfiabilityConstantsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : generalizedSatisfiabilityConstantsDec S [true] = false := by
  have h : bitDecode (α := GeneralizedSatisfiabilityConstantsInstance) [true] = none := rfl
  simp [generalizedSatisfiabilityConstantsDec, h]

/-- Entries: `(0, x)` is the variable `x`, `(1, 1)` is `T` and `(1, 0)` is `F`. -/
example (t : ℕ → Bool) :
    entryValue t (0, 3) = t 3 ∧ entryValue t (1, 1) = true ∧ entryValue t (1, 0) = false := by
  simp [entryValue]

/-- The constant `T` in the relation `{T}` needs no variables. -/
example : generalizedSatisfiabilityConstantsDec S (bitEncode (0, [[[(1, 1)]]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => true, by
    unfold entryValue; decide⟩

/-- The constant `F` is not in `{T}`, whatever the assignment. -/
example : ¬ GeneralizedSatisfiabilityConstantsFeasible S (0, [[[(1, 0)]]]) := by
  rintro ⟨t, h⟩
  simpa [entryValue] using h _ (List.mem_singleton_self _) [(1, 0)] (by simp)

/-- An entry `(1, 2)` is neither a variable nor a constant, so the instance is rejected. -/
example : generalizedSatisfiabilityConstantsDec S (bitEncode (0, [[[(1, 2)]]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- The relation `x₀ ≠ x₁` on two coordinates; it contains neither constant tuple, so neither
of Schaefer's first two alternatives holds for it. -/
private abbrev Neq : Relation := (2, [[true, false], [false, true]])

example : ¬ List.replicate Neq.1 true ∈ Neq.2 ∧ ¬ List.replicate Neq.1 false ∈ Neq.2 := by
  decide

/-- `x₀ ≠ x₁` is equivalent to the CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` over the coordinates `0, 1`. -/
private theorem neq_cnf :
    IsEquivalentCNF Neq [[(0, true), (1, true)], [(0, false), (1, false)]] := by
  refine ⟨by decide, fun t => ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies
  simp only [List.forall_mem_cons, List.not_mem_nil]
  simp only [Holds, CNFLiteral.Satisfies, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, false_imp_iff, implies_true, and_true]
  cases h0 : t 0 <;> cases h1 : t 1 <;> simp

/-- `x₀ ≠ x₁` is the solution set of the single equation `x₀ + x₁ = 1` over `GF(2)`, with `T`
read as `1`. -/
private theorem neq_affine : IsAffine Neq :=
  ⟨1, fun _ _ => 1, fun _ => 1, fun t => by
    simp only [Holds, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, one_mul]
    simp only [Fin.val_zero, Fin.val_one]
    rcases Bool.eq_false_or_eq_true (t 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (t 1) with h1 | h1 <;> simp [h0, h1] <;> decide⟩

/-- `[x₀ ≠ x₁]` is tractable with constants through the CNF alternative (at most two literals per
clause) and through the affine alternative. -/
example : ConstantsTractable [Neq] :=
  Or.inr (Or.inr (Or.inl fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, neq_cnf, by decide⟩))

example : ConstantsTractable [Neq] :=
  Or.inr (Or.inr (Or.inr fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact neq_affine))

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstants
