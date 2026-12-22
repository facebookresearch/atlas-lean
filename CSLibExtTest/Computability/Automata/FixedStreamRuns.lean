/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FixedStreamRuns
public meta import CSLibExt.Computability.Automata.FixedStreamRuns

open FixedRuns
#guard (cap Bool 2).eval [] == 0
#guard (cap Bool 2).eval [true,false] == 2
#guard (cap Bool 2).eval [false,false,false,true] == 3
example : occurs (fun _ => true) 100 := ⟨0,by simp⟩
example : ¬occurs (fun _ => false) 1 := by rintro ⟨i,h⟩; have := h 0 (by decide); contradiction
