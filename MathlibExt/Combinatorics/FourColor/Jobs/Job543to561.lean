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
# Reducibility checks for configurations 543 to 561

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
543 to 561 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 543: the packed trace
set after 12 rounds from `checkStartSet cf543`. -/
def s_cf543_1 : ℕ := nat_eval% (checkRounds cf543 12 (checkStartSet cf543))

/-- Segment 1 of the reducibility check of configuration 543. -/
theorem seg_cf543_1 : checkRounds cf543 12 (checkStartSet cf543) = s_cf543_1 := by
  decide +kernel

/-- The reducibility check of configuration 543 succeeds from its last checkpoint. -/
theorem fin_cf543 : checkFrom 300 cf543 s_cf543_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 544: the packed trace
set after 12 rounds from `checkStartSet cf544`. -/
def s_cf544_1 : ℕ := nat_eval% (checkRounds cf544 12 (checkStartSet cf544))

/-- Segment 1 of the reducibility check of configuration 544. -/
theorem seg_cf544_1 : checkRounds cf544 12 (checkStartSet cf544) = s_cf544_1 := by
  decide +kernel

/-- The reducibility check of configuration 544 succeeds from its last checkpoint. -/
theorem fin_cf544 : checkFrom 300 cf544 s_cf544_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 545. -/
theorem chk_cf545 : checkConfig 300 cf545 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 546. -/
theorem chk_cf546 : checkConfig 300 cf546 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 547. -/
theorem chk_cf547 : checkConfig 300 cf547 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 548. -/
theorem chk_cf548 : checkConfig 300 cf548 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 549. -/
theorem chk_cf549 : checkConfig 300 cf549 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 550. -/
theorem chk_cf550 : checkConfig 300 cf550 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 551. -/
theorem chk_cf551 : checkConfig 300 cf551 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 552: the packed trace
set after 12 rounds from `checkStartSet cf552`. -/
def s_cf552_1 : ℕ := nat_eval% (checkRounds cf552 12 (checkStartSet cf552))

/-- Segment 1 of the reducibility check of configuration 552. -/
theorem seg_cf552_1 : checkRounds cf552 12 (checkStartSet cf552) = s_cf552_1 := by
  decide +kernel

/-- The reducibility check of configuration 552 succeeds from its last checkpoint. -/
theorem fin_cf552 : checkFrom 300 cf552 s_cf552_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 553. -/
theorem chk_cf553 : checkConfig 300 cf553 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 554. -/
theorem chk_cf554 : checkConfig 300 cf554 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 555: the packed trace
set after 12 rounds from `checkStartSet cf555`. -/
def s_cf555_1 : ℕ := nat_eval% (checkRounds cf555 12 (checkStartSet cf555))

/-- Segment 1 of the reducibility check of configuration 555. -/
theorem seg_cf555_1 : checkRounds cf555 12 (checkStartSet cf555) = s_cf555_1 := by
  decide +kernel

/-- The reducibility check of configuration 555 succeeds from its last checkpoint. -/
theorem fin_cf555 : checkFrom 300 cf555 s_cf555_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 556. -/
theorem chk_cf556 : checkConfig 300 cf556 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 557. -/
theorem chk_cf557 : checkConfig 300 cf557 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 558. -/
theorem chk_cf558 : checkConfig 300 cf558 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 559. -/
theorem chk_cf559 : checkConfig 300 cf559 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 560. -/
theorem chk_cf560 : checkConfig 300 cf560 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 561. -/
theorem chk_cf561 : checkConfig 300 cf561 = true := by decide +kernel

end MetaMathlibExt.FourColor
