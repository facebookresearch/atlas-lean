/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graphs.ComponentFlipColorFibers
public meta import MathlibExt.Combinatorics.Graphs.ComponentFlipColorFibers

open PaletteFlips SimpleGraph
private def base : (⊥ : SimpleGraph Bool).Coloring Bool := Coloring.mk id (by simp)
example (v : Bool) : coordinates _ base (fun _ => true) v = !v := by
  rw [apply_flag]; change (v ^^ true)=!v; simp
example := count _ base
