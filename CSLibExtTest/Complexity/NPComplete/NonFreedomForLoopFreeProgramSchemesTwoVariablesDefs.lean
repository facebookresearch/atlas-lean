/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonFreedomForLoopFreeProgramSchemesTwoVariablesDefs

namespace MetaMathlibExt.Complexity.NPComplete.NonFreedomForLoopFreeProgramSchemesTwoVariables

open NonFreedomForLoopFreeProgramSchemes
  (NonFreedomForLoopFreeProgramSchemesInstance NonFreedomForLoopFreeProgramSchemesFeasible
    FlowArc IsFlowPath Follows)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NonFreedomForLoopFreeProgramSchemesInstance) :
    nonFreedomForLoopFreeProgramSchemesTwoVariablesDec (bitEncode i) = true ↔
      WellFormed i ∧ NonFreedomForLoopFreeProgramSchemesFeasible i := by
  simp [nonFreedomForLoopFreeProgramSchemesTwoVariablesDec, bitDecode_bitEncode]

/-- A program with one function, one predicate and `v` variables: two tests of `P(x₀)`, then two
halts. The path `0, 1, 2` takes the true branch of the first test and the false branch of the
second, so no interpretation follows it. -/
private abbrev twoTests (v : ℕ) : NonFreedomForLoopFreeProgramSchemesInstance :=
  (1, 1, v, [(1, 0, 0, 1, 3), (1, 0, 0, 3, 2), (2, 0, 0, 0, 0), (2, 0, 0, 0, 0)])

/-- In `twoTests` every flow arc goes forward. -/
private theorem twoTests_forward (v k k' : ℕ) (h : FlowArc (twoTests v) k k') : k < k' := by
  rcases h with ⟨x, f, y, h, -⟩ | ⟨p, x, j, l, h, hk⟩
  · match k, h with
    | 0, h | 1, h | 2, h | 3, h | _ + 4, h => simp at h
  · match k, h with
    | 0, h => simp at h; omega
    | 1, h => simp at h; omega
    | 2, h | 3, h | _ + 4, h => simp at h

/-- `twoTests` has no flow cycle. -/
private theorem twoTests_acyclic (v : ℕ) : ∀ k, ¬ Relation.TransGen (FlowArc (twoTests v)) k k := by
  intro k h
  have key : ∀ {a b}, Relation.TransGen (FlowArc (twoTests v)) a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact twoTests_forward v _ _ h
    | tail _ h ih => exact ih.trans (twoTests_forward v _ _ h)
  exact lt_irrefl _ (key h)

/-- The path `0, 1, 2` is a flow path of `twoTests`. -/
private theorem twoTests_path (v : ℕ) : IsFlowPath (twoTests v) [0, 1, 2] := by
  refine ⟨rfl, by simp, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨Or.inr ⟨0, 0, 1, 3, rfl, Or.inl rfl⟩, Or.inr ⟨0, 0, 3, 2, rfl, Or.inr rfl⟩⟩

/-- No interpretation follows `0, 1, 2`: the first test needs `P(x₀)` true and the second false.
-/
private theorem twoTests_feasible (v : ℕ) :
    NonFreedomForLoopFreeProgramSchemesFeasible (twoTests v) := by
  refine ⟨[0, 1, 2], twoTests_path v, fun D fI pI σ h => ?_⟩
  simp only [Follows, List.getElem?_cons_zero, List.getElem?_cons_succ] at h
  by_cases hp : pI 0 (σ 0) = true <;> simp [hp] at h

/-- With two variables the non-free program is accepted. -/
example : nonFreedomForLoopFreeProgramSchemesTwoVariablesDec (bitEncode (twoTests 2)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨by decide, twoTests_acyclic 2⟩, rfl⟩, twoTests_feasible 2⟩

/-- With one variable the program is a non-free instance of the parent, but the restriction to
two variables rejects it. -/
example : NonFreedomForLoopFreeProgramSchemes.WellFormed (twoTests 1) ∧
    NonFreedomForLoopFreeProgramSchemesFeasible (twoTests 1) ∧
    nonFreedomForLoopFreeProgramSchemesTwoVariablesDec (bitEncode (twoTests 1)) = false := by
  have hw : ¬ WellFormed (twoTests 1) := fun h => absurd h.2 (by decide)
  exact ⟨⟨by decide, twoTests_acyclic 1⟩, twoTests_feasible 1,
    by simp [nonFreedomForLoopFreeProgramSchemesTwoVariablesDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonFreedomForLoopFreeProgramSchemesTwoVariablesDec [true] = false := by
  have h : bitDecode (α := NonFreedomForLoopFreeProgramSchemesInstance) [true] = none := rfl
  simp [nonFreedomForLoopFreeProgramSchemesTwoVariablesDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonFreedomForLoopFreeProgramSchemesTwoVariables
