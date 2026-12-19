/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PricedCyclicArcProbeGap
import Mathlib.Tactic

open InformationTheory Set

-- At unit travel price, hitting the worst-case ceiling 3/16 for every arc length
-- forces the probes a quarter of a turn apart.
example (s : ℝ) (hs : s∈Icc (0:ℝ) (1/2)) :
    (∀ p∈Icc (0:ℝ) (1/2),(p+max 0 (p-s))/2-p^2+s^2≤3/16) ↔ s=1/4 := by
  have h := (priced_cyclic_arc_probe_gap 1 (by norm_num)).2.2 s hs
  convert h using 1 <;> norm_num
