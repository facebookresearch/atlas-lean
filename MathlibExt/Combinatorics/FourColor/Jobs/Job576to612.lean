/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/job*.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.Configurations
public import MathlibExt.Combinatorics.FourColor.Reducibility.Check
meta import MathlibExt.Combinatorics.FourColor.Configurations
meta import MathlibExt.Combinatorics.FourColor.Reducibility.Check

/-!
# Reducibility checks for configurations 576 to 612

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
576 to 612 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 576. -/
theorem chk_cf576 : checkConfig 300 cf576 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 577. -/
theorem chk_cf577 : checkConfig 300 cf577 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 578. -/
theorem chk_cf578 : checkConfig 300 cf578 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 579. -/
theorem chk_cf579 : checkConfig 300 cf579 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 580. -/
theorem chk_cf580 : checkConfig 300 cf580 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 581. -/
theorem chk_cf581 : checkConfig 300 cf581 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 582. -/
theorem chk_cf582 : checkConfig 300 cf582 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 583. -/
theorem chk_cf583 : checkConfig 300 cf583 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 584. -/
theorem chk_cf584 : checkConfig 300 cf584 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 585. -/
theorem chk_cf585 : checkConfig 300 cf585 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 586. -/
theorem chk_cf586 : checkConfig 300 cf586 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 587. -/
theorem chk_cf587 : checkConfig 300 cf587 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 588. -/
theorem chk_cf588 : checkConfig 300 cf588 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 589. -/
theorem chk_cf589 : checkConfig 300 cf589 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 590. -/
theorem chk_cf590 : checkConfig 300 cf590 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 591. -/
theorem chk_cf591 : checkConfig 300 cf591 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 592. -/
theorem chk_cf592 : checkConfig 300 cf592 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 593. -/
theorem chk_cf593 : checkConfig 300 cf593 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 594. -/
theorem chk_cf594 : checkConfig 300 cf594 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 595. -/
theorem chk_cf595 : checkConfig 300 cf595 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 596. -/
theorem chk_cf596 : checkConfig 300 cf596 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 597: the packed trace
set after 12 rounds from `checkStartSet cf597`. -/
def s_cf597_1 : ℕ := nat_eval% (checkRounds cf597 12 (checkStartSet cf597))

/-- Segment 1 of the reducibility check of configuration 597. -/
theorem seg_cf597_1 : checkRounds cf597 12 (checkStartSet cf597) = s_cf597_1 := by
  decide +kernel

/-- The reducibility check of configuration 597 succeeds from its last checkpoint. -/
theorem fin_cf597 : checkFrom 300 cf597 s_cf597_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 598. -/
theorem chk_cf598 : checkConfig 300 cf598 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 599. -/
theorem chk_cf599 : checkConfig 300 cf599 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 600. -/
theorem chk_cf600 : checkConfig 300 cf600 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 601. -/
theorem chk_cf601 : checkConfig 300 cf601 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 602. -/
theorem chk_cf602 : checkConfig 300 cf602 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 603. -/
theorem chk_cf603 : checkConfig 300 cf603 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 604. -/
theorem chk_cf604 : checkConfig 300 cf604 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 605. -/
theorem chk_cf605 : checkConfig 300 cf605 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 606. -/
theorem chk_cf606 : checkConfig 300 cf606 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 607. -/
theorem chk_cf607 : checkConfig 300 cf607 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 608. -/
theorem chk_cf608 : checkConfig 300 cf608 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 609. -/
theorem chk_cf609 : checkConfig 300 cf609 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 610. -/
theorem chk_cf610 : checkConfig 300 cf610 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 611. -/
theorem chk_cf611 : checkConfig 300 cf611 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 612. -/
theorem chk_cf612 : checkConfig 300 cf612 = true := by decide +kernel

end MetaMathlibExt.FourColor
