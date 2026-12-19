/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoWidthUniformLocation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let L := fun s : ℕ => min (min s 2) (7-s)
    let g := fun s => (L s:ℝ)/2
    (∑ s∈range 8,∑ i∈range (L s+1),((i:ℝ)-g s)^2)/18=1/2 := by
  intro L g; have v := (two_width_uniform_location 2 5 (by decide)).1
  norm_num at v; simpa [L,g] using v
