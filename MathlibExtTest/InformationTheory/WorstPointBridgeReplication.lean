/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WorstPointBridgeReplication
import Mathlib.Tactic

open InformationTheory Set

-- Noise scales one and two on a gap of variance length 13: a worst risk of 91/16
-- is possible only if 3/13 of the budget goes to the left endpoint.
example (f : ℝ) (hf : f∈Ioo (0:ℝ) 1) :
    (∀ u∈Icc (0:ℝ) 1,13*u*(1-u)+(1-u)^2/f+(2*u)^2/(1-f)≤91/16) ↔ f=3/13 := by
  have h := (worst_point_bridge_replication 13 1 2 (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 f hf
  convert h using 1 <;> norm_num
