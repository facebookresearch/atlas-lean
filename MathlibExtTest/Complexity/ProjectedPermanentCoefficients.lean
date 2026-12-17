/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ProjectedPermanentCoefficients
public meta import MathlibExt.Complexity.ProjectedPermanentCoefficients

import Mathlib.Tactic
open PermProjection
private def allLive (_ _ : Fin 2) := true
example : (table allLive allLive).permanent.coeff 2 = 2 := by
  rw [histogram]; decide
example : (table (fun i j : Fin 2 => i == j) allLive).permanent.coeff 2 = 1 := by
  rw [histogram]; decide
