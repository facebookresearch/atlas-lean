/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Normal programs as stable-model instances

The list representation of a finite ground normal program used by the stable-model existence
problem.
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- List representation of a finite ground normal program for the Gelfond–Lifschitz reduct. -/
noncomputable def toStableModelInstance (P : NormalProgram ℕ) : StableModelExistenceInstance :=
  P.toList.map fun r => (r.head, r.pos.toList, r.neg.toList)

end Cslib.LogicProgramming.NormalProgram
