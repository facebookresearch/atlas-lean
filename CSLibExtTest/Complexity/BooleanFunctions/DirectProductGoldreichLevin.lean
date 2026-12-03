/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.DirectProductGoldreichLevin

namespace Cslib.Complexity.BooleanFunctions

-- Blocks (0,1) and (1,0), followed by mask (1,0). The oracle reads the second bit.
private def mixedInput (i : Fin 6) : Bool := decide (i.val = 1 ∨ i.val = 2 ∨ i.val = 4)

example : directProductGL (n := 2) (k := 2) (fun x => x 1) mixedInput = true := by
  rw [directProductGL_eq_true_iff]
  decide

-- Two true replies with both mask bits active cancel in the parity.
example : directProductGL (n := 1) (k := 2) (fun x => x 0) (fun _ => true) = false := by
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq, directProductGL_eq_true_iff]
  decide

-- A single active mask bit returns the one reply, and a zero mask erases it.
example : directProductGL (n := 1) (k := 1) (fun x => x 0) (fun _ => true) = true := by
  rw [directProductGL_eq_true_iff]
  decide

example : directProductGL (n := 1) (k := 1) (fun _ => true) (fun i => i == 0) = false := by
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq, directProductGL_eq_true_iff]
  decide

-- No queries versus one query on an empty block.
example : directProductGL (n := 2) (k := 0) (fun _ => true) (fun _ => true) = false := by
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq, directProductGL_eq_true_iff]
  decide

example : directProductGL (n := 0) (k := 1) (fun _ => true) (fun _ => true) = true := by
  rw [directProductGL_eq_true_iff]
  decide

-- A client can serialize the query batch into a two-element list before it chooses the oracle.
example : ∃ (queries : List (Fin 2 → Bool)) (h : queries.length = 2)
    (combine : (Fin 2 → Bool) → Bool),
    ∀ f : (Fin 2 → Bool) → Bool,
      directProductGL (k := 2) f mixedInput = combine (fun i => f (queries.get (i.cast h.symm))) := by
  obtain ⟨query, combine, h⟩ := directProductGL_nonadaptive (n := 2) (k := 2) mixedInput
  refine ⟨List.ofFn query, List.length_ofFn, combine, ?_⟩
  intro f
  simpa only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] using h f

end Cslib.Complexity.BooleanFunctions
