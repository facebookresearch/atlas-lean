/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceStream

/-!
# The literal traversal indexed by encounter position

Each fragment is the endpoint word from the corresponding literal and the exact preceding
prefix. This exposes the index correspondence without changing the machine or its output.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Computability

/-- Keep the graph endpoint fragments as a list before concatenation. -/
def literalEndpointPieces (keys : List (List Bool)) (sizes : List ℕ) :
    List (List Bool) → List (ℕ × Bool) → List (List Bool)
  | _, [] => []
  | before, x :: xs => labeledLiteralWord keys before sizes x ::
      literalEndpointPieces keys sizes (encodeNat x.1 :: before) xs

/-- Each input literal produces one fragment. -/
@[simp] theorem literalEndpointPieces_length (keys before : List (List Bool))
    (sizes : List ℕ) (ls : List (ℕ × Bool)) :
    (literalEndpointPieces keys sizes before ls).length = ls.length := by
  induction ls generalizing before with
  | nil => rfl
  | cons lit ls ih => simp only [literalEndpointPieces, List.length_cons, ih]

/-- The stream is the concatenation of its fragments, in encounter order. -/
theorem labeledStreamWord_eq_flatten (keys before : List (List Bool))
    (sizes : List ℕ) (ls : List (ℕ × Bool)) :
    labeledStreamWord keys sizes before ls =
      (literalEndpointPieces keys sizes before ls).flatten := by
  induction ls generalizing before with
  | nil => rfl
  | cons lit ls ih => simp only [labeledStreamWord, literalEndpointPieces, List.flatten_cons, ih]

/-- Reading a fragment at the given position uses exactly the earlier raw-name prefix. -/
theorem literalEndpointPieces_getElem (keys before : List (List Bool)) (sizes : List ℕ)
    (ls : List (ℕ × Bool)) (i : ℕ) (hi : i < ls.length) :
    (literalEndpointPieces keys sizes before ls)[i]'(by
      simpa only [literalEndpointPieces_length] using hi) =
      labeledLiteralWord keys (((ls.take i).map fun x => encodeNat x.1).reverse ++ before)
        sizes ls[i] := by
  induction ls generalizing i before with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      change (literalEndpointPieces keys sizes (encodeNat x.1 :: before) xs)[i]'_ = _
      rw [ih (encodeNat x.1 :: before) i hi']
      simp only [List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.getElem_cons_succ]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
