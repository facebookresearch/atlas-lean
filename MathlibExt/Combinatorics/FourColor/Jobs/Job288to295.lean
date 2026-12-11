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
# Reducibility checks for configurations 288 to 295

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
288 to 295 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 288: the packed trace
set after 12 rounds from `checkStartSet cf288`. -/
def s_cf288_1 : ℕ := nat_eval% (checkRounds cf288 12 (checkStartSet cf288))

/-- Segment 1 of the reducibility check of configuration 288. -/
theorem seg_cf288_1 : checkRounds cf288 12 (checkStartSet cf288) = s_cf288_1 := by
  decide +kernel

/-- The reducibility check of configuration 288 succeeds from its last checkpoint. -/
theorem fin_cf288 : checkFrom 300 cf288 s_cf288_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 289: the packed trace
set after 12 rounds from `checkStartSet cf289`. -/
def s_cf289_1 : ℕ := nat_eval% (checkRounds cf289 12 (checkStartSet cf289))

/-- Segment 1 of the reducibility check of configuration 289. -/
theorem seg_cf289_1 : checkRounds cf289 12 (checkStartSet cf289) = s_cf289_1 := by
  decide +kernel

/-- The reducibility check of configuration 289 succeeds from its last checkpoint. -/
theorem fin_cf289 : checkFrom 300 cf289 s_cf289_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 290: the packed trace
set after 12 rounds from `checkStartSet cf290`. -/
def s_cf290_1 : ℕ := nat_eval% (checkRounds cf290 12 (checkStartSet cf290))

/-- Segment 1 of the reducibility check of configuration 290. -/
theorem seg_cf290_1 : checkRounds cf290 12 (checkStartSet cf290) = s_cf290_1 := by
  decide +kernel

/-- The reducibility check of configuration 290 succeeds from its last checkpoint. -/
theorem fin_cf290 : checkFrom 300 cf290 s_cf290_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 291: the packed trace
set after 12 rounds from `checkStartSet cf291`. -/
def s_cf291_1 : ℕ := nat_eval% (checkRounds cf291 12 (checkStartSet cf291))

/-- Segment 1 of the reducibility check of configuration 291. -/
theorem seg_cf291_1 : checkRounds cf291 12 (checkStartSet cf291) = s_cf291_1 := by
  decide +kernel

/-- The reducibility check of configuration 291 succeeds from its last checkpoint. -/
theorem fin_cf291 : checkFrom 300 cf291 s_cf291_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 292: the packed trace
set after 12 rounds from `checkStartSet cf292`. -/
def s_cf292_1 : ℕ := nat_eval% (checkRounds cf292 12 (checkStartSet cf292))

/-- Segment 1 of the reducibility check of configuration 292. -/
theorem seg_cf292_1 : checkRounds cf292 12 (checkStartSet cf292) = s_cf292_1 := by
  decide +kernel

/-- The reducibility check of configuration 292 succeeds from its last checkpoint. -/
theorem fin_cf292 : checkFrom 300 cf292 s_cf292_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 293: the packed trace
set after 12 rounds from `checkStartSet cf293`. -/
def s_cf293_1 : ℕ := nat_eval% (checkRounds cf293 12 (checkStartSet cf293))

/-- Segment 1 of the reducibility check of configuration 293. -/
theorem seg_cf293_1 : checkRounds cf293 12 (checkStartSet cf293) = s_cf293_1 := by
  decide +kernel

/-- The reducibility check of configuration 293 succeeds from its last checkpoint. -/
theorem fin_cf293 : checkFrom 300 cf293 s_cf293_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 294: the packed trace
set after 12 rounds from `checkStartSet cf294`. -/
def s_cf294_1 : ℕ := nat_eval% (checkRounds cf294 12 (checkStartSet cf294))

/-- Segment 1 of the reducibility check of configuration 294. -/
theorem seg_cf294_1 : checkRounds cf294 12 (checkStartSet cf294) = s_cf294_1 := by
  decide +kernel

/-- The reducibility check of configuration 294 succeeds from its last checkpoint. -/
theorem fin_cf294 : checkFrom 300 cf294 s_cf294_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 295: the packed trace
set after 12 rounds from `checkStartSet cf295`. -/
def s_cf295_1 : ℕ := nat_eval% (checkRounds cf295 12 (checkStartSet cf295))

/-- Segment 1 of the reducibility check of configuration 295. -/
theorem seg_cf295_1 : checkRounds cf295 12 (checkStartSet cf295) = s_cf295_1 := by
  decide +kernel

/-- The reducibility check of configuration 295 succeeds from its last checkpoint. -/
theorem fin_cf295 : checkFrom 300 cf295 s_cf295_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
