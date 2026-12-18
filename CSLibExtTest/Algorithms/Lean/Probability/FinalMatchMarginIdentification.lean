/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.FinalMatchMarginIdentification
public meta import CSLibExt.Algorithms.Lean.Probability.FinalMatchMarginIdentification

import Mathlib.Data.Fintype.Basic

open FinalMargins
#guard (report (fun _ _ : Fin 2 => 2) (fun i j => if i=j then 2 else 0)).1 0 == 2
