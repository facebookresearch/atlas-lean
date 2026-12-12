/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CyclicSearchMinimaxInspection
public meta import CSLibExt.Algorithms.Lean.Probability.CyclicSearchMinimaxInspection

import Mathlib.Data.Fintype.Basic

open CycleSeek
#guard cost (fun _ : Fin 3 => 2) Fin.val 1 == 4
