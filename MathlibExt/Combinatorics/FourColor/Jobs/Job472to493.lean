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
# Reducibility checks for configurations 472 to 493

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
472 to 493 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 472. -/
theorem chk_cf472 : checkConfig 300 cf472 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 473. -/
theorem chk_cf473 : checkConfig 300 cf473 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 474. -/
theorem chk_cf474 : checkConfig 300 cf474 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 475. -/
theorem chk_cf475 : checkConfig 300 cf475 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 476. -/
theorem chk_cf476 : checkConfig 300 cf476 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 477. -/
theorem chk_cf477 : checkConfig 300 cf477 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 478. -/
theorem chk_cf478 : checkConfig 300 cf478 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 479. -/
theorem chk_cf479 : checkConfig 300 cf479 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 480. -/
theorem chk_cf480 : checkConfig 300 cf480 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 481. -/
theorem chk_cf481 : checkConfig 300 cf481 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 482. -/
theorem chk_cf482 : checkConfig 300 cf482 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 483. -/
theorem chk_cf483 : checkConfig 300 cf483 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 484. -/
theorem chk_cf484 : checkConfig 300 cf484 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 485. -/
theorem chk_cf485 : checkConfig 300 cf485 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 486. -/
theorem chk_cf486 : checkConfig 300 cf486 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 487: the packed trace
set after 12 rounds from `checkStartSet cf487`. -/
def s_cf487_1 : ℕ := nat_eval% (checkRounds cf487 12 (checkStartSet cf487))

/-- Segment 1 of the reducibility check of configuration 487. -/
theorem seg_cf487_1 : checkRounds cf487 12 (checkStartSet cf487) = s_cf487_1 := by
  decide +kernel

/-- The reducibility check of configuration 487 succeeds from its last checkpoint. -/
theorem fin_cf487 : checkFrom 300 cf487 s_cf487_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 488: the packed trace
set after 12 rounds from `checkStartSet cf488`. -/
def s_cf488_1 : ℕ := nat_eval% (checkRounds cf488 12 (checkStartSet cf488))

/-- Segment 1 of the reducibility check of configuration 488. -/
theorem seg_cf488_1 : checkRounds cf488 12 (checkStartSet cf488) = s_cf488_1 := by
  decide +kernel

/-- The reducibility check of configuration 488 succeeds from its last checkpoint. -/
theorem fin_cf488 : checkFrom 300 cf488 s_cf488_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 489: the packed trace
set after 12 rounds from `checkStartSet cf489`. -/
def s_cf489_1 : ℕ := nat_eval% (checkRounds cf489 12 (checkStartSet cf489))

/-- Segment 1 of the reducibility check of configuration 489. -/
theorem seg_cf489_1 : checkRounds cf489 12 (checkStartSet cf489) = s_cf489_1 := by
  decide +kernel

/-- The reducibility check of configuration 489 succeeds from its last checkpoint. -/
theorem fin_cf489 : checkFrom 300 cf489 s_cf489_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 490: the packed trace
set after 12 rounds from `checkStartSet cf490`. -/
def s_cf490_1 : ℕ := nat_eval% (checkRounds cf490 12 (checkStartSet cf490))

/-- Segment 1 of the reducibility check of configuration 490. -/
theorem seg_cf490_1 : checkRounds cf490 12 (checkStartSet cf490) = s_cf490_1 := by
  decide +kernel

/-- The reducibility check of configuration 490 succeeds from its last checkpoint. -/
theorem fin_cf490 : checkFrom 300 cf490 s_cf490_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 491. -/
theorem chk_cf491 : checkConfig 300 cf491 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 492. -/
theorem chk_cf492 : checkConfig 300 cf492 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 493: the packed trace
set after 12 rounds from `checkStartSet cf493`. -/
def s_cf493_1 : ℕ := nat_eval% (checkRounds cf493 12 (checkStartSet cf493))

/-- Segment 1 of the reducibility check of configuration 493. -/
theorem seg_cf493_1 : checkRounds cf493 12 (checkStartSet cf493) = s_cf493_1 := by
  decide +kernel

/-- The reducibility check of configuration 493 succeeds from its last checkpoint. -/
theorem fin_cf493 : checkFrom 300 cf493 s_cf493_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
