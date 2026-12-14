/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ShallowLeafFourierCorrelation

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open BooleanCube StatMech.OSSS

-- Distinct leaves may receive different real values even if their Boolean tags agree.
example (i : Fin 1) (u v : ℝ) (x : BoolCube 1) :
    (DecisionTree.node i (.leaf true) (.leaf true)).readLeaf (u,v) x = if x i then u else v := rfl

example (a : BoolCube 1) (v : ℝ) : ∃ S : Finset (Fin 1), S ⊆ ∅ ∧
    |v| ≤ |boolFourierCoeff 1 (fun _ => v) S| := by
  simpa only [DecisionTree.queried,DecisionTree.readLeaf,card_empty,pow_zero,div_one,mem_powerset]
    using shallow_leaf_fourier_correlation (.leaf false) v a
