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
# Reducibility checks for configurations 614 to 629

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
614 to 629 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 614: the packed trace
set after 12 rounds from `checkStartSet cf614`. -/
def s_cf614_1 : ℕ := nat_eval% (checkRounds cf614 12 (checkStartSet cf614))

/-- Segment 1 of the reducibility check of configuration 614. -/
theorem seg_cf614_1 : checkRounds cf614 12 (checkStartSet cf614) = s_cf614_1 := by
  decide +kernel

/-- The reducibility check of configuration 614 succeeds from its last checkpoint. -/
theorem fin_cf614 : checkFrom 300 cf614 s_cf614_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 615: the packed trace
set after 12 rounds from `checkStartSet cf615`. -/
def s_cf615_1 : ℕ := nat_eval% (checkRounds cf615 12 (checkStartSet cf615))

/-- Segment 1 of the reducibility check of configuration 615. -/
theorem seg_cf615_1 : checkRounds cf615 12 (checkStartSet cf615) = s_cf615_1 := by
  decide +kernel

/-- The reducibility check of configuration 615 succeeds from its last checkpoint. -/
theorem fin_cf615 : checkFrom 300 cf615 s_cf615_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 616. -/
theorem chk_cf616 : checkConfig 300 cf616 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 617. -/
theorem chk_cf617 : checkConfig 300 cf617 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 618: the packed trace
set after 12 rounds from `checkStartSet cf618`. -/
def s_cf618_1 : ℕ := nat_eval% (checkRounds cf618 12 (checkStartSet cf618))

/-- Segment 1 of the reducibility check of configuration 618. -/
theorem seg_cf618_1 : checkRounds cf618 12 (checkStartSet cf618) = s_cf618_1 := by
  decide +kernel

/-- The reducibility check of configuration 618 succeeds from its last checkpoint. -/
theorem fin_cf618 : checkFrom 300 cf618 s_cf618_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 619: the packed trace
set after 12 rounds from `checkStartSet cf619`. -/
def s_cf619_1 : ℕ := nat_eval% (checkRounds cf619 12 (checkStartSet cf619))

/-- Segment 1 of the reducibility check of configuration 619. -/
theorem seg_cf619_1 : checkRounds cf619 12 (checkStartSet cf619) = s_cf619_1 := by
  decide +kernel

/-- The reducibility check of configuration 619 succeeds from its last checkpoint. -/
theorem fin_cf619 : checkFrom 300 cf619 s_cf619_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 620: the packed trace
set after 12 rounds from `checkStartSet cf620`. -/
def s_cf620_1 : ℕ := nat_eval% (checkRounds cf620 12 (checkStartSet cf620))

/-- Segment 1 of the reducibility check of configuration 620. -/
theorem seg_cf620_1 : checkRounds cf620 12 (checkStartSet cf620) = s_cf620_1 := by
  decide +kernel

/-- The reducibility check of configuration 620 succeeds from its last checkpoint. -/
theorem fin_cf620 : checkFrom 300 cf620 s_cf620_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 621: the packed trace
set after 12 rounds from `checkStartSet cf621`. -/
def s_cf621_1 : ℕ := nat_eval% (checkRounds cf621 12 (checkStartSet cf621))

/-- Segment 1 of the reducibility check of configuration 621. -/
theorem seg_cf621_1 : checkRounds cf621 12 (checkStartSet cf621) = s_cf621_1 := by
  decide +kernel

/-- The reducibility check of configuration 621 succeeds from its last checkpoint. -/
theorem fin_cf621 : checkFrom 300 cf621 s_cf621_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 622. -/
theorem chk_cf622 : checkConfig 300 cf622 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 623. -/
theorem chk_cf623 : checkConfig 300 cf623 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 624. -/
theorem chk_cf624 : checkConfig 300 cf624 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 625. -/
theorem chk_cf625 : checkConfig 300 cf625 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 626. -/
theorem chk_cf626 : checkConfig 300 cf626 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 627. -/
theorem chk_cf627 : checkConfig 300 cf627 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 628. -/
theorem chk_cf628 : checkConfig 300 cf628 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 629. -/
theorem chk_cf629 : checkConfig 300 cf629 = true := by decide +kernel

end MetaMathlibExt.FourColor
