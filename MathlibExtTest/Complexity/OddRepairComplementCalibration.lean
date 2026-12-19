/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddRepairComplementCalibration
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate all sixteen actual error masks and their repair tickets.
-- At site i, weights dᵢ+1 and dᵢ-1 give mean 1/dᵢ. Multiply by the
-- appropriate products of dᵢ to compare gain-normalized reports.
example :
    let bit := fun (w : Fin 16) i => if w.val.testBit i then (-1:ℤ) else 1
    let chi := fun (w : Fin 16) (m : ℕ) => ∏ i : Fin 4,if m.testBit i.val then bit w i.val else 1
    let num := fun (d : Fin 4 → ℤ) (p q : ℤ) (m : ℕ) =>
      (∏ i : Fin 4,(if m.testBit (Fin.val i) then d i else 1))*∑ w : Fin 16,
        (∏ i : Fin 4,(d i+bit w i.val))*chi w m*(if chi w 15= -1 then q-2*p else q)
    let A := num ![8,2,2,2] 1 2; let B := num ![27,3,3,3] 243 512
    let same := fun m => A m*(27*3^3*512)=B m*(8*2^3*2)
    (∀ i : Fin 4,same (2^i.val)) ∧ same 14 ∧ ¬same 13 := by
  intro bit chi num A B same; refine ⟨?_,by decide⟩; intro i; fin_cases i <;> decide
