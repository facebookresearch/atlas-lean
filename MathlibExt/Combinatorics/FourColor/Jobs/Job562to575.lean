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
# Reducibility checks for configurations 562 to 575

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
562 to 575 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 562: the packed trace
set after 12 rounds from `checkStartSet cf562`. -/
def s_cf562_1 : ℕ := nat_eval% (checkRounds cf562 12 (checkStartSet cf562))

/-- Segment 1 of the reducibility check of configuration 562. -/
theorem seg_cf562_1 : checkRounds cf562 12 (checkStartSet cf562) = s_cf562_1 := by
  decide +kernel

/-- Checkpoint 2 of the Kempe closure of configuration 562: the packed trace
set after 24 rounds from `checkStartSet cf562`. -/
def s_cf562_2 : ℕ := nat_eval% (checkRounds cf562 12 (s_cf562_1))

/-- Segment 2 of the reducibility check of configuration 562. -/
theorem seg_cf562_2 : checkRounds cf562 12 (s_cf562_1) = s_cf562_2 := by
  decide +kernel

/-- Checkpoint 3 of the Kempe closure of configuration 562: the packed trace
set after 36 rounds from `checkStartSet cf562`. -/
def s_cf562_3 : ℕ := nat_eval% (checkRounds cf562 12 (s_cf562_2))

/-- Segment 3 of the reducibility check of configuration 562. -/
theorem seg_cf562_3 : checkRounds cf562 12 (s_cf562_2) = s_cf562_3 := by
  decide +kernel

/-- Checkpoint 4 of the Kempe closure of configuration 562: the packed trace
set after 48 rounds from `checkStartSet cf562`. -/
def s_cf562_4 : ℕ := nat_eval% (checkRounds cf562 12 (s_cf562_3))

/-- Segment 4 of the reducibility check of configuration 562. -/
theorem seg_cf562_4 : checkRounds cf562 12 (s_cf562_3) = s_cf562_4 := by
  decide +kernel

/-- Checkpoint 5 of the Kempe closure of configuration 562: the packed trace
set after 60 rounds from `checkStartSet cf562`. -/
def s_cf562_5 : ℕ := nat_eval% (checkRounds cf562 12 (s_cf562_4))

/-- Segment 5 of the reducibility check of configuration 562. -/
theorem seg_cf562_5 : checkRounds cf562 12 (s_cf562_4) = s_cf562_5 := by
  decide +kernel

/-- Checkpoint 6 of the Kempe closure of configuration 562: the packed trace
set after 72 rounds from `checkStartSet cf562`. -/
def s_cf562_6 : ℕ := nat_eval% (checkRounds cf562 12 (s_cf562_5))

/-- Segment 6 of the reducibility check of configuration 562. -/
theorem seg_cf562_6 : checkRounds cf562 12 (s_cf562_5) = s_cf562_6 := by
  decide +kernel

/-- The reducibility check of configuration 562 succeeds from its last checkpoint. -/
theorem fin_cf562 : checkFrom 300 cf562 s_cf562_6 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 563: the packed trace
set after 12 rounds from `checkStartSet cf563`. -/
def s_cf563_1 : ℕ := nat_eval% (checkRounds cf563 12 (checkStartSet cf563))

/-- Segment 1 of the reducibility check of configuration 563. -/
theorem seg_cf563_1 : checkRounds cf563 12 (checkStartSet cf563) = s_cf563_1 := by
  decide +kernel

/-- The reducibility check of configuration 563 succeeds from its last checkpoint. -/
theorem fin_cf563 : checkFrom 300 cf563 s_cf563_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 564: the packed trace
set after 12 rounds from `checkStartSet cf564`. -/
def s_cf564_1 : ℕ := nat_eval% (checkRounds cf564 12 (checkStartSet cf564))

/-- Segment 1 of the reducibility check of configuration 564. -/
theorem seg_cf564_1 : checkRounds cf564 12 (checkStartSet cf564) = s_cf564_1 := by
  decide +kernel

/-- The reducibility check of configuration 564 succeeds from its last checkpoint. -/
theorem fin_cf564 : checkFrom 300 cf564 s_cf564_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 565. -/
theorem chk_cf565 : checkConfig 300 cf565 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 566. -/
theorem chk_cf566 : checkConfig 300 cf566 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 567. -/
theorem chk_cf567 : checkConfig 300 cf567 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 568. -/
theorem chk_cf568 : checkConfig 300 cf568 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 569. -/
theorem chk_cf569 : checkConfig 300 cf569 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 570. -/
theorem chk_cf570 : checkConfig 300 cf570 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 571. -/
theorem chk_cf571 : checkConfig 300 cf571 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 572. -/
theorem chk_cf572 : checkConfig 300 cf572 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 573. -/
theorem chk_cf573 : checkConfig 300 cf573 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 574. -/
theorem chk_cf574 : checkConfig 300 cf574 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 575. -/
theorem chk_cf575 : checkConfig 300 cf575 = true := by decide +kernel

end MetaMathlibExt.FourColor
