/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LevelTwoNetworkEnumeration

/-! # Boundary and coefficient checks for level-two generator specifications -/

@[expose] public section

open Phylogenetics.LevelTwo PowerSeries

-- One more size than the eight five-term prefixes, using the labelled normalization.
example : labelledCoeff false .treeChild 5 = 5732775 := by decide +kernel

-- At size four even the two galled tree-child planarity regimes are distinguishable.
example : labelledCoeff true .galledTreeChild 3 < labelledCoeff false .galledTreeChild 3 := by
  decide +kernel

example (outer : Bool) (f : Family) : constantCoeff (egf outer f) = 0 := by
  exact (lagrangeSolution_spec _ _).1
