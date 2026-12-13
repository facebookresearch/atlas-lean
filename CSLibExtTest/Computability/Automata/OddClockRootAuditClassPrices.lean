/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.OddClockRootAuditClassPrices
public meta import CSLibExt.Computability.Automata.OddClockRootAuditClassPrices

import Mathlib.Tactic
open ClockRootAudit
example : row 1 (id : Unit → Unit) (fun _ => 2)
    (row 1 id (fun _ => 2) ((),0)) = ((),1) := by decide
private def w (i : Fin 3) : ℚ := ![9,2,3] i
example (B : ℚ) : (∃ (x : Fin 3 → Nat) (y z : Unit → Nat),
    (∀ i j, i ≠ j → 5 ≤ x i+x j) ∧ (∀ j,5 ≤ y j+z j) ∧
    (∑ i,w i*x i)+(∑ j,(4*(y j:ℚ)+6*z j))≤B) ↔ 45≤B := by
  have h:=price (I:=Fin 3) (J:=Unit) 2 w (fun _ => 4) (fun _ => 6)
    (by decide) (by decide) 0 (by decide) B
  convert h using 2; norm_num [w,Fin.sum_univ_three,Finset.sum_erase_eq_sub]
