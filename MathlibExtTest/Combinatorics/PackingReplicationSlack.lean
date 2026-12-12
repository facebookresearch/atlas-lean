/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PackingReplicationSlack
import Mathlib.Tactic

/-! # Replication slack in a finite set packing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.2, pp. 73–74; §7.4.2, Definition 7.21, p. 233. Vadhan defines set designs with bounded intersections and asks for packings. The necessary budget and equality criterion are proved here. -/

open MathlibExt.Combinatorics.PackingReplicationSlack
namespace PackingReplicationSlackTest
-- In the triangle of two-point blocks, every point is in precisely two blocks.
example : rep (fun i : Fin 3 ↦ Finset.univ.erase i) 0=2 := by decide +kernel
end PackingReplicationSlackTest
