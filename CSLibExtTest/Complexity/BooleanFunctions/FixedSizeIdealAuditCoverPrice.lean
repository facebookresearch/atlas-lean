/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FixedSizeIdealAuditCoverPrice
public meta import CSLibExt.Complexity.BooleanFunctions.FixedSizeIdealAuditCoverPrice

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
open IdealAudit Finset
private def origin : Finset (Finset (Fin 2)) := {∅,{0}}
example : closed origin ∧ exchange origin {0} {1} ∧ ¬exchange origin ∅ {1} := by
  unfold exchange closed; decide
