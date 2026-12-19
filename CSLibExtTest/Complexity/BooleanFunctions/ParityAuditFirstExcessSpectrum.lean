/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ParityAuditFirstExcessSpectrum
public meta import CSLibExt.Complexity.BooleanFunctions.ParityAuditFirstExcessSpectrum

import Mathlib.Tactic
open PanelExcess Finset
private def B (i : Fin 3) := univ.erase i
example : hits B (fun j => if j=0 then 1 else 2) 0=4 ∧
    hits B (fun j => if j=0 then 1 else 2) 1=3 := by decide
example : (∑ i, (hits B (fun j => if j=0 then 1 else 2) i - 3))=1 := by decide
