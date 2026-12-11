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
# Reducibility checks for configurations 613 to 613

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
613 to 613 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 613: the packed trace
set after 12 rounds from `checkStartSet cf613`. -/
def s_cf613_1 : ℕ := nat_eval% (checkRounds cf613 12 (checkStartSet cf613))

/-- Segment 1 of the reducibility check of configuration 613. -/
theorem seg_cf613_1 : checkRounds cf613 12 (checkStartSet cf613) = s_cf613_1 := by
  decide +kernel

/-- Checkpoint 2 of the Kempe closure of configuration 613: the packed trace
set after 24 rounds from `checkStartSet cf613`. -/
def s_cf613_2 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_1))

/-- Segment 2 of the reducibility check of configuration 613. -/
theorem seg_cf613_2 : checkRounds cf613 12 (s_cf613_1) = s_cf613_2 := by
  decide +kernel

/-- Checkpoint 3 of the Kempe closure of configuration 613: the packed trace
set after 36 rounds from `checkStartSet cf613`. -/
def s_cf613_3 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_2))

/-- Segment 3 of the reducibility check of configuration 613. -/
theorem seg_cf613_3 : checkRounds cf613 12 (s_cf613_2) = s_cf613_3 := by
  decide +kernel

/-- Checkpoint 4 of the Kempe closure of configuration 613: the packed trace
set after 48 rounds from `checkStartSet cf613`. -/
def s_cf613_4 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_3))

/-- Segment 4 of the reducibility check of configuration 613. -/
theorem seg_cf613_4 : checkRounds cf613 12 (s_cf613_3) = s_cf613_4 := by
  decide +kernel

/-- Checkpoint 5 of the Kempe closure of configuration 613: the packed trace
set after 60 rounds from `checkStartSet cf613`. -/
def s_cf613_5 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_4))

/-- Segment 5 of the reducibility check of configuration 613. -/
theorem seg_cf613_5 : checkRounds cf613 12 (s_cf613_4) = s_cf613_5 := by
  decide +kernel

/-- Checkpoint 6 of the Kempe closure of configuration 613: the packed trace
set after 72 rounds from `checkStartSet cf613`. -/
def s_cf613_6 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_5))

/-- Segment 6 of the reducibility check of configuration 613. -/
theorem seg_cf613_6 : checkRounds cf613 12 (s_cf613_5) = s_cf613_6 := by
  decide +kernel

/-- Checkpoint 7 of the Kempe closure of configuration 613: the packed trace
set after 84 rounds from `checkStartSet cf613`. -/
def s_cf613_7 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_6))

/-- Segment 7 of the reducibility check of configuration 613. -/
theorem seg_cf613_7 : checkRounds cf613 12 (s_cf613_6) = s_cf613_7 := by
  decide +kernel

/-- Checkpoint 8 of the Kempe closure of configuration 613: the packed trace
set after 96 rounds from `checkStartSet cf613`. -/
def s_cf613_8 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_7))

/-- Segment 8 of the reducibility check of configuration 613. -/
theorem seg_cf613_8 : checkRounds cf613 12 (s_cf613_7) = s_cf613_8 := by
  decide +kernel

/-- Checkpoint 9 of the Kempe closure of configuration 613: the packed trace
set after 108 rounds from `checkStartSet cf613`. -/
def s_cf613_9 : ℕ := nat_eval% (checkRounds cf613 12 (s_cf613_8))

/-- Segment 9 of the reducibility check of configuration 613. -/
theorem seg_cf613_9 : checkRounds cf613 12 (s_cf613_8) = s_cf613_9 := by
  decide +kernel

/-- The reducibility check of configuration 613 succeeds from its last checkpoint. -/
theorem fin_cf613 : checkFrom 300 cf613 s_cf613_9 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
