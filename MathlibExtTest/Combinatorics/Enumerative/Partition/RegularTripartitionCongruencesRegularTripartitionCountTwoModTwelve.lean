/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoModTwelve
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for the modulo twelve tripartition congruences

Each of the four progressions is exercised with positive parameters, using longer geometric sums.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 3, eqs. (31)–(34).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoModTwelve

open MetaMathlibExt

example : 12 ∣ regularTripartitionCount 2 9568 := by
  have h := (regularTripartitionCount_two_mod_twelve 1 1).1
  norm_num [Finset.sum_range_succ] at h
  exact h

example : 12 ∣ regularTripartitionCount 2 11755 := by
  have h := (regularTripartitionCount_two_mod_twelve 1 1).2.1
  norm_num [Finset.sum_range_succ] at h
  exact h

example : 12 ∣ regularTripartitionCount 2 1063 := by
  have h := (regularTripartitionCount_two_mod_twelve 1 1).2.2.1
  norm_num [Finset.sum_range_succ] at h
  exact h

example : 12 ∣ regularTripartitionCount 2 1306 := by
  have h := (regularTripartitionCount_two_mod_twelve 1 1).2.2.2
  norm_num [Finset.sum_range_succ] at h
  exact h

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoModTwelve
