/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.TwoPatchStreamHarvest
import Mathlib.Tactic.NormNum

open TwoPatchStreamHarvest

private def exampleStream : Stream := ⟨1, 1, 1, 2, 5, 5, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- At the downstream-only allocation the drift exactly offsets the difference in harvest.
example : exampleStream.IsEquilibrium 0 (4, 4) := by
  norm_num [Stream.IsEquilibrium, exampleStream]

example : ¬ exampleStream.IsEquilibrium 1 (4, 4) := by
  norm_num [Stream.IsEquilibrium, exampleStream]
