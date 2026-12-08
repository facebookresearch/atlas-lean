/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Haplotyping.CoverageMEC

/-! # Tests for the coverage-parameterized MEC model -/

namespace CSLibExtTest.Bioinformatics.Haplotyping.CoverageMEC

open Cslib.Bioinformatics.Haplotyping.CoverageMEC

/-- Row `0` is observed at sites `0` and `2` with a gap at `1`; row `1` only at site `1`. -/
private def M : FragmentMatrix 2 3 := ![![some true, none, some false], ![none, some true, none]]

-- A row covers the gap between its observed sites.
example : coveringRows M 1 = {0, 1} := by decide +kernel
example : coveringRows M 2 = {0} := by decide +kernel
example : coverage M = 2 := by decide +kernel

-- An observed entry costs one when it differs from the haplotype, a gap costs nothing.
example : entryError (some true) false = 1 := rfl
example : entryError none true = 0 := rfl

-- Putting both rows in group `0` with haplotype `(true, true, false)` corrects nothing.
example : assemblyCost M (fun _ => false) (![true, true, false]) (![false, false, false]) = 0 := by
  decide +kernel

-- The column cost counts minority entries in both groups.
example : columnCost M 1 ∅ = 0 := by decide +kernel

end CSLibExtTest.Bioinformatics.Haplotyping.CoverageMEC
