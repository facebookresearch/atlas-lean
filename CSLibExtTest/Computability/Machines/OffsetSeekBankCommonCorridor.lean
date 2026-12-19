/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OffsetSeekBankCommonCorridor
public meta import CSLibExt.Computability.Machines.OffsetSeekBankCommonCorridor

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
open SeekGrid
example : contrast (bill (fun i : Fin 2 => if i=0 then (-2:ℤ) else 5)
    (fun j : Fin 2 => if j=0 then 1 else 9) (fun _ => 13) (fun _ => 4)) 0 0 1 1=8 := by
  decide
private def r : Fin 3 → Fin 3 := ![1,1,2]
private def c : Fin 3 → Fin 3 := ![1,2,1]
private def v : Fin 3 → Nat := ![0,1,1]
example : ¬∃ x y a b : Fin 3 → ℤ, Monotone x ∧ Monotone y ∧
    ∀ k,contrast (bill x y a b) 0 0 (r k) (c k)=2*(v k:ℤ) := by
  intro alleged; have h:=(partialGrid 0 0 (fun _ => Fin.zero_le _) (fun _ => Fin.zero_le _)
    r c v).1 alleged
  have clash:=h.2.2 0; revert clash; decide
