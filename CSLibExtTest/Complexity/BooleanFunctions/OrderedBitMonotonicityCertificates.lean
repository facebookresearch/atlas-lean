/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OrderedBitMonotonicityCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.OrderedBitMonotonicityCertificates

import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin

open MonoEvidence
private def x (i : Fin 3) := i.val != 0
example : ¬Cert x {2} := by
  intro c; have m : Monotone x := by unfold Monotone; decide
  have h := ((classify x).1 m).1 {2} |>.1 c
  exact h.2 0 (by decide) 1 (by decide) (by decide)

private def inverted (i : Fin 3) := i.val==0
example : Cert inverted {0,2} := by
  have no : ¬Monotone inverted := by intro m; have h := @m 0 2 (by decide); contradiction
  exact (((classify inverted).2 no).1 _).2 ⟨0,by decide,2,by decide,by decide,rfl,rfl⟩
