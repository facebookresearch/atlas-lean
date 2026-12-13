/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.SparseWordProjectionCycleLocality
public meta import MathlibExt.Combinatorics.Words.SparseWordProjectionCycleLocality

import Mathlib.Tactic
open ProjectionHole
private def r (x y : Fin 4) := y=x+1
example : hole (fun i j : Fin 4 => r i j ∨ r j i) 4 := by
  refine ⟨id,Function.injective_id,?_⟩; unfold r; decide
