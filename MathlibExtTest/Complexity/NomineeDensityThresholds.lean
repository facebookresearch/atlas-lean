/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NomineeDensityThresholds
import Mathlib.Tactic

-- Equal proposal tickets for five names. Favor either of the first two over
-- any of the last three, at a bounded advantage, regardless of its role.
private def wins (i : ℕ) := ((List.range 5).flatMap fun a => (List.range 5).map fun b =>
  let first := if a<2 ∧ 2≤b then 3 else if b<2 ∧ 2≤a then 1 else 2
  (if a=i then first else 0)+(if b=i then 4-first else 0)).sum

example : (List.range 5).map wins=[26,26,16,16,16] ∧
    (26+26:ℕ)-40=12 ∧ (26:ℕ)-20<8 := by decide
