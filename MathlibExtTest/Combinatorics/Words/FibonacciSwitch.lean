/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.BinaryWordDeletion
import MathlibExt.Combinatorics.Words.FibonacciIccanobiF
import MathlibExt.Combinatorics.Words.FibonacciSwitch

open MetaMathlibExt

-- Compute the finite prefix via the independent iccanobiF formula, not the switch.
private theorem fibWord_four : fibWord 4 = [false, true, false, false, true, false, true, false] := by
  have h := (fibonacci_iccanobiF_conjugate_a 2 (by decide)).1
  have hm : (fibWord 4).map (!·) = [true, false, true, true, false, true, false, true] := by
    apply List.append_cancel_left (as := [true, false])
    exact h.trans (by decide)
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Bool.not) hm

private theorem fibPrefix (i : ℕ) (hi : i < 8) :
    fibInf i = [false, true, false, false, true, false, true, false].getD i false := by
  simpa only [fibWord_four] using (fibInf_agrees 4 i (by simpa [fibWord_four] using hi)).symm

-- The input begins `ab`. Its two images are `aab` and `ab`, so the result starts
-- with `aabab`. Independently check this also by deleting the leading pair.
example :
    (List.ofFn fun j : Fin 2 => !fibInf j).flatMap
        (fun x => if x then [true, true, false] else [true, false]) =
      [true, true, false, true, false] ∧
    List.ofFn (fun j : Fin 5 => deletion (fun i => !fibInf i) j) =
      [true, true, false, true, false] := by
  have ha : (!fibInf 0) = true := by rw [fibPrefix 0 (by decide)]; rfl
  have hb : (!fibInf 1) = false := by rw [fibPrefix 1 (by decide)]; rfl
  constructor
  · have h : List.ofFn (fun j : Fin 2 => !fibInf j) = [true, false] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      exact congrArg₂ (fun a b => [a, b]) ha hb
    rw [h]
    decide
  · rw [deletion_of_head_ab ha hb]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
      fibPrefix 2 (by decide), fibPrefix 3 (by decide), fibPrefix 4 (by decide),
      fibPrefix 5 (by decide), fibPrefix 6 (by decide)]
    decide

-- A client can use the public switch theorem with the two explicit blocks.
example :
    IsSubstitutionImage (fun b => if b then [true, true, false] else [true, false])
      (fun i => !fibInf i) (deletion (fun i => !fibInf i)) :=
  fibonacci_switch
