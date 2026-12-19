/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.LabelledRingSlideNetTrafficRealization
public meta import MathlibExt.Combinatorics.Words.LabelledRingSlideNetTrafficRealization

import Mathlib.Tactic
open RingSlides

example : tape 3 1 (fun i => i / 3) := by
  refine ⟨?_,?_⟩ <;> intro i <;> dsimp <;> omega
example : ¬tape 3 1 (fun _ => 0) := by
  intro h; have b:=h.2 0; norm_num at b

private def initial (i : ℤ) : ℤ := (i+2)/3 + (i+1)/3
example : tape 3 2 initial := by
  refine ⟨?_,?_⟩ <;> intro i <;> dsimp [initial] <;> omega
example : (initial 1)%2 ≠ (initial 1-1)%2 := by decide
