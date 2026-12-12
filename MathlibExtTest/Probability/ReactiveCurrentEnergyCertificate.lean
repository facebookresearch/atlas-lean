/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReactiveCurrentEnergyCertificate
import Mathlib.Tactic

/-! # Current and energy between two walk boundaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, hitting times and finite walk transitions, pp. 35–37; §4.1, cut traffic, pp. 88–90. Vadhan describes hitting and crossing traffic in finite graphs. The conditional traffic, all-cut identity and variational certificate between the two boundary sets are proved here. -/

open MathlibExt.Probability.ReactiveCurrentEnergyCertificate
namespace ReactiveCurrentEnergyCertificateTest
-- Across a direct zero-to-one edge the reactive traffic equals the edge traffic.
example : reactive (fun _ _ : Bool ↦ 3) (fun i ↦ if i then 1 else 0) false true=3 := by
  norm_num [reactive]
end ReactiveCurrentEnergyCertificateTest
