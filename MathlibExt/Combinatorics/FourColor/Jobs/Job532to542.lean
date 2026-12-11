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
# Reducibility checks for configurations 532 to 542

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
532 to 542 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 532: the packed trace
set after 12 rounds from `checkStartSet cf532`. -/
def s_cf532_1 : ℕ := nat_eval% (checkRounds cf532 12 (checkStartSet cf532))

/-- Segment 1 of the reducibility check of configuration 532. -/
theorem seg_cf532_1 : checkRounds cf532 12 (checkStartSet cf532) = s_cf532_1 := by
  decide +kernel

/-- The reducibility check of configuration 532 succeeds from its last checkpoint. -/
theorem fin_cf532 : checkFrom 300 cf532 s_cf532_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 533: the packed trace
set after 12 rounds from `checkStartSet cf533`. -/
def s_cf533_1 : ℕ := nat_eval% (checkRounds cf533 12 (checkStartSet cf533))

/-- Segment 1 of the reducibility check of configuration 533. -/
theorem seg_cf533_1 : checkRounds cf533 12 (checkStartSet cf533) = s_cf533_1 := by
  decide +kernel

/-- The reducibility check of configuration 533 succeeds from its last checkpoint. -/
theorem fin_cf533 : checkFrom 300 cf533 s_cf533_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 534: the packed trace
set after 12 rounds from `checkStartSet cf534`. -/
def s_cf534_1 : ℕ := nat_eval% (checkRounds cf534 12 (checkStartSet cf534))

/-- Segment 1 of the reducibility check of configuration 534. -/
theorem seg_cf534_1 : checkRounds cf534 12 (checkStartSet cf534) = s_cf534_1 := by
  decide +kernel

/-- The reducibility check of configuration 534 succeeds from its last checkpoint. -/
theorem fin_cf534 : checkFrom 300 cf534 s_cf534_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 535: the packed trace
set after 12 rounds from `checkStartSet cf535`. -/
def s_cf535_1 : ℕ := nat_eval% (checkRounds cf535 12 (checkStartSet cf535))

/-- Segment 1 of the reducibility check of configuration 535. -/
theorem seg_cf535_1 : checkRounds cf535 12 (checkStartSet cf535) = s_cf535_1 := by
  decide +kernel

/-- The reducibility check of configuration 535 succeeds from its last checkpoint. -/
theorem fin_cf535 : checkFrom 300 cf535 s_cf535_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 536: the packed trace
set after 12 rounds from `checkStartSet cf536`. -/
def s_cf536_1 : ℕ := nat_eval% (checkRounds cf536 12 (checkStartSet cf536))

/-- Segment 1 of the reducibility check of configuration 536. -/
theorem seg_cf536_1 : checkRounds cf536 12 (checkStartSet cf536) = s_cf536_1 := by
  decide +kernel

/-- The reducibility check of configuration 536 succeeds from its last checkpoint. -/
theorem fin_cf536 : checkFrom 300 cf536 s_cf536_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 537. -/
theorem chk_cf537 : checkConfig 300 cf537 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 538. -/
theorem chk_cf538 : checkConfig 300 cf538 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 539. -/
theorem chk_cf539 : checkConfig 300 cf539 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 540. -/
theorem chk_cf540 : checkConfig 300 cf540 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 541: the packed trace
set after 12 rounds from `checkStartSet cf541`. -/
def s_cf541_1 : ℕ := nat_eval% (checkRounds cf541 12 (checkStartSet cf541))

/-- Segment 1 of the reducibility check of configuration 541. -/
theorem seg_cf541_1 : checkRounds cf541 12 (checkStartSet cf541) = s_cf541_1 := by
  decide +kernel

/-- The reducibility check of configuration 541 succeeds from its last checkpoint. -/
theorem fin_cf541 : checkFrom 300 cf541 s_cf541_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 542: the packed trace
set after 12 rounds from `checkStartSet cf542`. -/
def s_cf542_1 : ℕ := nat_eval% (checkRounds cf542 12 (checkStartSet cf542))

/-- Segment 1 of the reducibility check of configuration 542. -/
theorem seg_cf542_1 : checkRounds cf542 12 (checkStartSet cf542) = s_cf542_1 := by
  decide +kernel

/-- The reducibility check of configuration 542 succeeds from its last checkpoint. -/
theorem fin_cf542 : checkFrom 300 cf542 s_cf542_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
