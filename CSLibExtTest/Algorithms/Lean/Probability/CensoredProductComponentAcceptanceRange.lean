/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CensoredProductComponentAcceptanceRange
public meta import CSLibExt.Algorithms.Lean.Probability.CensoredProductComponentAcceptanceRange

import Mathlib.Tactic
open AcceptedProduct
private def allowed (i j : Bool) := i==j
private noncomputable def p (i : Bool) : ℝ := if i then 2/3 else 1/3
private noncomputable def q (i : Bool) : ℝ := if i then 1/3 else 2/3
example (i j : Bool) : edge allowed p q (4/9) i j =
    edge allowed (fun _ => 1/2) (fun _ => 1/2) (1/2) i j := by
  cases i <;> cases j <;> norm_num [edge,allowed,p,q]
