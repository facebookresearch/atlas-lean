/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.HepaticClearanceOrdering
import Mathlib.Tactic.NormNum

/-!
# Tests for hepatic clearance ordering

The instance `QH = 2`, `fu = 1/2`, `CLint = 4` has extraction parameter `1`.
These tests exercise the clearance identities, strict bounds, low- and high-extraction
limits, and surviving-fraction identity and limit.
-/

namespace DomainsTest.Biology.HepaticClearanceOrdering

open Filter Set Topology WantedExt.Biology.HepaticClearanceOrderingWanted

example : clearanceWS 2 (1 / 2) 4 = 1 := by
  have h := (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).1
  convert h using 1; norm_num [extractionWS]

example : clearancePT 2 (1 / 2) 4 = 2 * (1 - Real.exp (-1)) := by
  have h := (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.1
  convert h using 1; norm_num [extractionPT]

example : (0 : ℝ) < 1 ∧ 1 < 2 * (1 - Real.exp (-1)) ∧
    2 * (1 - Real.exp (-1)) < 2 := by
  have h := (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 1 (by norm_num)
  convert h using 1 <;> norm_num [extractionWS, extractionPT]

example : Tendsto (fun y : ℝ => (y / (1 + y)) / y)
    (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
  exact (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.1

example : Tendsto (fun y : ℝ => (1 - Real.exp (-y)) / y)
    (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
  exact (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1

example : Tendsto (fun y : ℝ => 2 * (y / (1 + y))) atTop (𝓝 2) := by
  exact (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1

example : Tendsto (fun y : ℝ => 2 * (1 - Real.exp (-y))) atTop (𝓝 2) := by
  exact (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.1

example : (1 - extractionPT 1) / (1 - extractionWS 1) = 2 * Real.exp (-1) := by
  have h := (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.1 1 (by norm_num)
  convert h using 1; norm_num

example : Tendsto (fun y : ℝ => (1 - extractionPT y) / (1 - extractionWS y))
    atTop (𝓝 0) := by
  exact (hepatic_clearance_ordering (QH := 2) (fu := 1 / 2) (CLint := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2

end DomainsTest.Biology.HepaticClearanceOrdering
