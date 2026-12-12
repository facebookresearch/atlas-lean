/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ExactFactorStartIncidenceClosure
public meta import MathlibExt.Combinatorics.Words.ExactFactorStartIncidenceClosure

open FactorStarts
example : Match (fun _ : Fin 2 => true) (fun i : Nat => decide (i<2)) 0 := by
  intro j; have h := j.isLt; simp [h]
