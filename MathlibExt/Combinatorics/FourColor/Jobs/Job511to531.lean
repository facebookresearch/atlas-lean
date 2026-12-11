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
# Reducibility checks for configurations 511 to 531

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
511 to 531 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 511: the packed trace
set after 12 rounds from `checkStartSet cf511`. -/
def s_cf511_1 : ℕ := nat_eval% (checkRounds cf511 12 (checkStartSet cf511))

/-- Segment 1 of the reducibility check of configuration 511. -/
theorem seg_cf511_1 : checkRounds cf511 12 (checkStartSet cf511) = s_cf511_1 := by
  decide +kernel

/-- The reducibility check of configuration 511 succeeds from its last checkpoint. -/
theorem fin_cf511 : checkFrom 300 cf511 s_cf511_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 512. -/
theorem chk_cf512 : checkConfig 300 cf512 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 513: the packed trace
set after 12 rounds from `checkStartSet cf513`. -/
def s_cf513_1 : ℕ := nat_eval% (checkRounds cf513 12 (checkStartSet cf513))

/-- Segment 1 of the reducibility check of configuration 513. -/
theorem seg_cf513_1 : checkRounds cf513 12 (checkStartSet cf513) = s_cf513_1 := by
  decide +kernel

/-- The reducibility check of configuration 513 succeeds from its last checkpoint. -/
theorem fin_cf513 : checkFrom 300 cf513 s_cf513_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 514. -/
theorem chk_cf514 : checkConfig 300 cf514 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 515. -/
theorem chk_cf515 : checkConfig 300 cf515 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 516. -/
theorem chk_cf516 : checkConfig 300 cf516 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 517. -/
theorem chk_cf517 : checkConfig 300 cf517 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 518. -/
theorem chk_cf518 : checkConfig 300 cf518 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 519: the packed trace
set after 12 rounds from `checkStartSet cf519`. -/
def s_cf519_1 : ℕ := nat_eval% (checkRounds cf519 12 (checkStartSet cf519))

/-- Segment 1 of the reducibility check of configuration 519. -/
theorem seg_cf519_1 : checkRounds cf519 12 (checkStartSet cf519) = s_cf519_1 := by
  decide +kernel

/-- The reducibility check of configuration 519 succeeds from its last checkpoint. -/
theorem fin_cf519 : checkFrom 300 cf519 s_cf519_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 520. -/
theorem chk_cf520 : checkConfig 300 cf520 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 521. -/
theorem chk_cf521 : checkConfig 300 cf521 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 522. -/
theorem chk_cf522 : checkConfig 300 cf522 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 523. -/
theorem chk_cf523 : checkConfig 300 cf523 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 524. -/
theorem chk_cf524 : checkConfig 300 cf524 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 525. -/
theorem chk_cf525 : checkConfig 300 cf525 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 526. -/
theorem chk_cf526 : checkConfig 300 cf526 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 527. -/
theorem chk_cf527 : checkConfig 300 cf527 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 528. -/
theorem chk_cf528 : checkConfig 300 cf528 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 529. -/
theorem chk_cf529 : checkConfig 300 cf529 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 530. -/
theorem chk_cf530 : checkConfig 300 cf530 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 531: the packed trace
set after 12 rounds from `checkStartSet cf531`. -/
def s_cf531_1 : ℕ := nat_eval% (checkRounds cf531 12 (checkStartSet cf531))

/-- Segment 1 of the reducibility check of configuration 531. -/
theorem seg_cf531_1 : checkRounds cf531 12 (checkStartSet cf531) = s_cf531_1 := by
  decide +kernel

/-- The reducibility check of configuration 531 succeeds from its last checkpoint. -/
theorem fin_cf531 : checkFrom 300 cf531 s_cf531_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
