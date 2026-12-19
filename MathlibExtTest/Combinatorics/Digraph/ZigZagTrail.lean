/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.ZigZagTrail

/-! # Orientation matters for zig-zag adjacency -/

private def chain : Digraph (Fin 3) := ⟨fun x y => y.val = x.val + 1⟩

example : ¬ chain.zigZagGraph.Adj ⟨(0, 1), rfl⟩ ⟨(1, 2), rfl⟩ := by
  rintro ⟨_, h | h⟩ <;> contradiction
