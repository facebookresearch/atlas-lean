/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LimitedSwitchParentReports
import Mathlib.Tactic

/-! # Mixed-parent reports with few switches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163. Vadhan asks about recovery when a reply can come from either secret at each question. This counting problem restricts switches along an ordered transcript for a fixed pair of parents; it does not solve the unrestricted recovery problem. -/

open MathlibExt.InformationTheory.LimitedSwitchParentReports
namespace LimitedSwitchParentReportsTest
-- With distinct parental symbols at three visible positions, switching just at
-- boundary zero keeps the initial symbol once and the other symbol twice.
example : report (fun _ : Fin 3 ↦ true) (fun _ ↦ false) true {0} 0=true ∧
    report (fun _ : Fin 3 ↦ true) (fun _ ↦ false) true {0} 2=false := by decide +kernel
end LimitedSwitchParentReportsTest
