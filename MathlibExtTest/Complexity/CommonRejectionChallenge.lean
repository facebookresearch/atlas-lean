/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CommonRejectionChallenge
public meta import MathlibExt.Complexity.CommonRejectionChallenge

open CommonChallenge
private def diag (w r : Fin 3) (_ : Unit) : Bool := w == r
#guard (answerable diag 1).card == 1
#guard (answerable (fun (w r : Fin 3) (_ : Unit) => w == 1 && r == 0) 0).card == 0
example : (∀ r, ∃ w a, diag w r a = true) ∧ ¬∃ r, ∀ w a, diag w r a = false := by decide
example : Fintype.card (Fin 3) * (answerable diag 1).card = Fintype.card (Fin 3) := by decide
