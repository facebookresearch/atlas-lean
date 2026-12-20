/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownPolarityWordReports
import Mathlib.Tactic

/-! # Binary decoding with unknown global polarity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan discusses symmetric Hamming substitutions. The extra polarity choice is shared by all coordinates within one transmission; it is not an independent per-symbol flip. -/

open MathlibExt.InformationTheory.UnknownPolarityWordReports
namespace UnknownPolarityWordReportsTest
-- The distance from all zeroes to all ones is two, but they share the zero report
-- with no paid edits, by reversing the global polarity of the second word.
example : hammingDist (fun _ : Bool ↦ false) (fun _ ↦ true)=2 ∧
    reports (fun _ : Bool ↦ true) 0 (fun _ ↦ false) := by unfold reports; decide +kernel
end UnknownPolarityWordReportsTest
