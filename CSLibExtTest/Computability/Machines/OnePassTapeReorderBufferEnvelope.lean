/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OnePassTapeReorderBufferEnvelope
public meta import CSLibExt.Computability.Machines.OnePassTapeReorderBufferEnvelope

open StreamBuffer
example : ¬Ready [0,1,0] [0,0,1] 2 2 := by intro h; have v : 2 ≤ 1 := h 0; omega
example : Ready [0,1,0] [0,0,1] 3 2 := by intro a; by_cases h : a=0 <;> simp [h,List.count_cons]
