/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AffineTapeSpanContainmentLaws
public meta import CSLibExt.Computability.Machines.AffineTapeSpanContainmentLaws

import Mathlib.Tactic
open SpanMeter
private noncomputable def first (k : ℕ) : ℝ := if k=0 then 0 else if k=1 then 1/2 else 1
private noncomputable def high (k : ℕ) : ℝ := if k=0 then 0 else if k=1 then 3/4 else 1
private noncomputable def low (k : ℕ) : ℝ := if k=0 then 0 else if k=1 then 1/4 else 1
example (i j : ℕ) (lt : i<j) (bound : j≤2) :
    readout first first 0 1 i j=readout high low (1/13) (12/13) i j := by
  interval_cases j <;> interval_cases i <;> norm_num [readout,first,high,low] at *
