/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.ThueMorsePrinter
meta import CSLibExt.Computability.OneTapeMachine.ThueMorsePrinter

open CSLibExt.Computability.OneTapeMachine
open MetaMathlibExt (thueMorse)

private def correctPrefix (n t : ℕ) : Bool :=
  (List.range n).all fun i =>
    (run thueMorsePrinter [] t).tape (i : ℤ) == inputSymbol thueMorsePrinter (thueMorse i)

-- The origin is blank initially; at time two the next value is still a pending symbol.
#guard (run thueMorsePrinter [] 0).tape 0 == 0
#guard (run thueMorsePrinter [] 2).tape 1 == 4
#guard (run thueMorsePrinter [] 3).tape 1 == 2

-- Inspect every intermediate step during subsequent outward and return sweeps.
#guard (List.range 40).all fun j => correctPrefix 9 (81 + j)
#guard correctPrefix 17 289

example (t : ℕ) (ht : 121 ≤ t) :
    (run thueMorsePrinter [] t).tape 10 = inputSymbol thueMorsePrinter false := by
  have h := thueMorsePrinter_stabilizes 11 t ht ⟨10, by decide⟩
  change (run thueMorsePrinter [] t).tape 10 = inputSymbol thueMorsePrinter (thueMorse 10) at h
  rw [show thueMorse 10 = false by decide +kernel] at h
  exact h
