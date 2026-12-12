/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DoubleMarkovIndependence

open InformationTheory Finset

-- A deterministic first bit is independent of the two fair side bits despite zero triple masses.
example := by
  let q := fun (a _ _ : Bool) => if a then (1 : ℝ) / 4 else 0
  have h := double_markov_independence q (by intro a b c; cases a <;> norm_num [q])
    (by norm_num [q]) (by intro b c; norm_num [q])
  apply h.mpr
  intro a b c; cases a <;> norm_num [q]
