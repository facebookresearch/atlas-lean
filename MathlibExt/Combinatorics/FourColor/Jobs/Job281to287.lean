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
# Reducibility checks for configurations 281 to 287

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
281 to 287 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 281: the packed trace
set after 12 rounds from `checkStartSet cf281`. -/
def s_cf281_1 : ℕ := nat_eval% (checkRounds cf281 12 (checkStartSet cf281))

/-- Segment 1 of the reducibility check of configuration 281. -/
theorem seg_cf281_1 : checkRounds cf281 12 (checkStartSet cf281) = s_cf281_1 := by
  decide +kernel

/-- Checkpoint 2 of the Kempe closure of configuration 281: the packed trace
set after 24 rounds from `checkStartSet cf281`. -/
def s_cf281_2 : ℕ := nat_eval% (checkRounds cf281 12 (s_cf281_1))

/-- Segment 2 of the reducibility check of configuration 281. -/
theorem seg_cf281_2 : checkRounds cf281 12 (s_cf281_1) = s_cf281_2 := by
  decide +kernel

/-- Checkpoint 3 of the Kempe closure of configuration 281: the packed trace
set after 36 rounds from `checkStartSet cf281`. -/
def s_cf281_3 : ℕ := nat_eval% (checkRounds cf281 12 (s_cf281_2))

/-- Segment 3 of the reducibility check of configuration 281. -/
theorem seg_cf281_3 : checkRounds cf281 12 (s_cf281_2) = s_cf281_3 := by
  decide +kernel

/-- The reducibility check of configuration 281 succeeds from its last checkpoint. -/
theorem fin_cf281 : checkFrom 300 cf281 s_cf281_3 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 282: the packed trace
set after 12 rounds from `checkStartSet cf282`. -/
def s_cf282_1 : ℕ := nat_eval% (checkRounds cf282 12 (checkStartSet cf282))

/-- Segment 1 of the reducibility check of configuration 282. -/
theorem seg_cf282_1 : checkRounds cf282 12 (checkStartSet cf282) = s_cf282_1 := by
  decide +kernel

/-- The reducibility check of configuration 282 succeeds from its last checkpoint. -/
theorem fin_cf282 : checkFrom 300 cf282 s_cf282_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 283: the packed trace
set after 12 rounds from `checkStartSet cf283`. -/
def s_cf283_1 : ℕ := nat_eval% (checkRounds cf283 12 (checkStartSet cf283))

/-- Segment 1 of the reducibility check of configuration 283. -/
theorem seg_cf283_1 : checkRounds cf283 12 (checkStartSet cf283) = s_cf283_1 := by
  decide +kernel

/-- The reducibility check of configuration 283 succeeds from its last checkpoint. -/
theorem fin_cf283 : checkFrom 300 cf283 s_cf283_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 284: the packed trace
set after 12 rounds from `checkStartSet cf284`. -/
def s_cf284_1 : ℕ := nat_eval% (checkRounds cf284 12 (checkStartSet cf284))

/-- Segment 1 of the reducibility check of configuration 284. -/
theorem seg_cf284_1 : checkRounds cf284 12 (checkStartSet cf284) = s_cf284_1 := by
  decide +kernel

/-- The reducibility check of configuration 284 succeeds from its last checkpoint. -/
theorem fin_cf284 : checkFrom 300 cf284 s_cf284_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 285. -/
theorem chk_cf285 : checkConfig 300 cf285 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 286: the packed trace
set after 12 rounds from `checkStartSet cf286`. -/
def s_cf286_1 : ℕ := nat_eval% (checkRounds cf286 12 (checkStartSet cf286))

/-- Segment 1 of the reducibility check of configuration 286. -/
theorem seg_cf286_1 : checkRounds cf286 12 (checkStartSet cf286) = s_cf286_1 := by
  decide +kernel

/-- The reducibility check of configuration 286 succeeds from its last checkpoint. -/
theorem fin_cf286 : checkFrom 300 cf286 s_cf286_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 287: the packed trace
set after 12 rounds from `checkStartSet cf287`. -/
def s_cf287_1 : ℕ := nat_eval% (checkRounds cf287 12 (checkStartSet cf287))

/-- Segment 1 of the reducibility check of configuration 287. -/
theorem seg_cf287_1 : checkRounds cf287 12 (checkStartSet cf287) = s_cf287_1 := by
  decide +kernel

/-- The reducibility check of configuration 287 succeeds from its last checkpoint. -/
theorem fin_cf287 : checkFrom 300 cf287 s_cf287_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
