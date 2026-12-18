/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedCherryDistributionUniformProbCherryCountMode

/-! # Tests for the mode of the PDA cherry law

Both halves of `uniformProb_cherryCount_mode` on concrete numbers of taxa:

* with `9` taxa the mode is `⌈9/4⌉ = 3`: the cherry probabilities rise from one cherry to two and
  three, then fall to four and to the largest possible count `4 = ⌊9/2⌋`; hence three cherries is
  strictly the most likely count;
* with `13` taxa the mode is `⌈13/4⌉ = 4`, and the probabilities fall all the way to the largest
  possible count `6 = ⌊13/2⌋`;
* with `12` taxa, where `n/4 = 3` is an integer, the mode is `3` and four cherries are already
  less likely.
-/

namespace DomainsTest.Biology.Phylogenetics.UnrootedCherryDistributionUniformProbCherryCountMode

open WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

/-! ### Nine taxa -/

/-- The increasing half with `9` taxa, at `k = 2` (the bottom of the range). -/
example : uniformProb 9 (· = 1) < uniformProb 9 (· = 2) :=
  (uniformProb_cherryCount_mode 9 (by norm_num)).1 2 le_rfl (by norm_num)

/-- The increasing half with `9` taxa, at `k = 3 = ⌈9/4⌉` (the top of the range). -/
example : uniformProb 9 (· = 2) < uniformProb 9 (· = 3) :=
  (uniformProb_cherryCount_mode 9 (by norm_num)).1 3 (by norm_num) (by norm_num)

/-- The decreasing half with `9` taxa, at the mode `k = 3`. -/
example : uniformProb 9 (· = 4) < uniformProb 9 (· = 3) :=
  (uniformProb_cherryCount_mode 9 (by norm_num)).2 3 (by norm_num) (by norm_num)

/-- The decreasing half with `9` taxa, at `k = 4`, the largest `k` with `2 k ≤ 9`. -/
example : uniformProb 9 (· = 5) < uniformProb 9 (· = 4) :=
  (uniformProb_cherryCount_mode 9 (by norm_num)).2 4 (by norm_num) (by norm_num)

/-- With `9` taxa, three cherries is strictly more likely than any other count from one to
five. -/
example : uniformProb 9 (· = 1) < uniformProb 9 (· = 3) ∧
    uniformProb 9 (· = 2) < uniformProb 9 (· = 3) ∧
    uniformProb 9 (· = 4) < uniformProb 9 (· = 3) ∧
    uniformProb 9 (· = 5) < uniformProb 9 (· = 3) := by
  obtain ⟨hup, hdown⟩ := uniformProb_cherryCount_mode 9 (by norm_num)
  have h12 : uniformProb 9 (· = 1) < uniformProb 9 (· = 2) := hup 2 le_rfl (by norm_num)
  have h23 : uniformProb 9 (· = 2) < uniformProb 9 (· = 3) := hup 3 (by norm_num) (by norm_num)
  have h43 : uniformProb 9 (· = 4) < uniformProb 9 (· = 3) :=
    hdown 3 (by norm_num) (by norm_num)
  have h54 : uniformProb 9 (· = 5) < uniformProb 9 (· = 4) :=
    hdown 4 (by norm_num) (by norm_num)
  exact ⟨h12.trans h23, h23, h43, h54.trans h43⟩

/-! ### Thirteen taxa -/

/-- With `13` taxa the probabilities rise up to the mode `⌈13/4⌉ = 4`. -/
example : uniformProb 13 (· = 3) < uniformProb 13 (· = 4) :=
  (uniformProb_cherryCount_mode 13 (by norm_num)).1 4 (by norm_num) (by norm_num)

/-- With `13` taxa the probabilities fall from the mode `4` down to `6 = ⌊13/2⌋` and beyond. -/
example : uniformProb 13 (· = 7) < uniformProb 13 (· = 6) ∧
    uniformProb 13 (· = 6) < uniformProb 13 (· = 5) ∧
    uniformProb 13 (· = 5) < uniformProb 13 (· = 4) := by
  obtain ⟨-, hdown⟩ := uniformProb_cherryCount_mode 13 (by norm_num)
  exact ⟨hdown 6 (by norm_num) (by norm_num), hdown 5 (by norm_num) (by norm_num),
    hdown 4 (by norm_num) (by norm_num)⟩

/-! ### Twelve taxa -/

/-- With `12` taxa, `n / 4 = 3` exactly: three cherries beat both two and four. -/
example : uniformProb 12 (· = 2) < uniformProb 12 (· = 3) ∧
    uniformProb 12 (· = 4) < uniformProb 12 (· = 3) := by
  obtain ⟨hup, hdown⟩ := uniformProb_cherryCount_mode 12 (by norm_num)
  exact ⟨hup 3 (by norm_num) (by norm_num), hdown 3 (by norm_num) (by norm_num)⟩

end DomainsTest.Biology.Phylogenetics.UnrootedCherryDistributionUniformProbCherryCountMode
