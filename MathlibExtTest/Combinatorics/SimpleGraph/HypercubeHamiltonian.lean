/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HypercubeHamiltonian

open SimpleGraph

-- The square has four different vertices, and the last word differs from the first at bit zero.
example : (reflectedGrayWords 2).map (fun w => (w 0, w 1)) =
    [(false, false), (false, true), (true, true), (true, false)] := by decide

-- Traversing the sole edge twice is not a Hamilton cycle.
example : ¬ (hypercubeGraph 1).IsHamiltonian :=
  not_isHamiltonian_of_card_eq_two (by simp)

example : (hypercubeGraph 3).IsHamiltonian := hypercubeGraph_isHamiltonian (by decide)
