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
# Reducibility checks for configurations 296 to 302

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
296 to 302 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 296: the packed trace
set after 12 rounds from `checkStartSet cf296`. -/
def s_cf296_1 : ℕ := nat_eval% (checkRounds cf296 12 (checkStartSet cf296))

/-- Segment 1 of the reducibility check of configuration 296. -/
theorem seg_cf296_1 : checkRounds cf296 12 (checkStartSet cf296) = s_cf296_1 := by
  decide +kernel

/-- The reducibility check of configuration 296 succeeds from its last checkpoint. -/
theorem fin_cf296 : checkFrom 300 cf296 s_cf296_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 297: the packed trace
set after 12 rounds from `checkStartSet cf297`. -/
def s_cf297_1 : ℕ := nat_eval% (checkRounds cf297 12 (checkStartSet cf297))

/-- Segment 1 of the reducibility check of configuration 297. -/
theorem seg_cf297_1 : checkRounds cf297 12 (checkStartSet cf297) = s_cf297_1 := by
  decide +kernel

/-- The reducibility check of configuration 297 succeeds from its last checkpoint. -/
theorem fin_cf297 : checkFrom 300 cf297 s_cf297_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 298: the packed trace
set after 12 rounds from `checkStartSet cf298`. -/
def s_cf298_1 : ℕ := nat_eval% (checkRounds cf298 12 (checkStartSet cf298))

/-- Segment 1 of the reducibility check of configuration 298. -/
theorem seg_cf298_1 : checkRounds cf298 12 (checkStartSet cf298) = s_cf298_1 := by
  decide +kernel

/-- The reducibility check of configuration 298 succeeds from its last checkpoint. -/
theorem fin_cf298 : checkFrom 300 cf298 s_cf298_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 299: the packed trace
set after 12 rounds from `checkStartSet cf299`. -/
def s_cf299_1 : ℕ := nat_eval% (checkRounds cf299 12 (checkStartSet cf299))

/-- Segment 1 of the reducibility check of configuration 299. -/
theorem seg_cf299_1 : checkRounds cf299 12 (checkStartSet cf299) = s_cf299_1 := by
  decide +kernel

/-- The reducibility check of configuration 299 succeeds from its last checkpoint. -/
theorem fin_cf299 : checkFrom 300 cf299 s_cf299_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 300: the packed trace
set after 12 rounds from `checkStartSet cf300`. -/
def s_cf300_1 : ℕ := nat_eval% (checkRounds cf300 12 (checkStartSet cf300))

/-- Segment 1 of the reducibility check of configuration 300. -/
theorem seg_cf300_1 : checkRounds cf300 12 (checkStartSet cf300) = s_cf300_1 := by
  decide +kernel

/-- The reducibility check of configuration 300 succeeds from its last checkpoint. -/
theorem fin_cf300 : checkFrom 300 cf300 s_cf300_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 301: the packed trace
set after 12 rounds from `checkStartSet cf301`. -/
def s_cf301_1 : ℕ := nat_eval% (checkRounds cf301 12 (checkStartSet cf301))

/-- Segment 1 of the reducibility check of configuration 301. -/
theorem seg_cf301_1 : checkRounds cf301 12 (checkStartSet cf301) = s_cf301_1 := by
  decide +kernel

/-- The reducibility check of configuration 301 succeeds from its last checkpoint. -/
theorem fin_cf301 : checkFrom 300 cf301 s_cf301_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 302: the packed trace
set after 12 rounds from `checkStartSet cf302`. -/
def s_cf302_1 : ℕ := nat_eval% (checkRounds cf302 12 (checkStartSet cf302))

/-- Segment 1 of the reducibility check of configuration 302. -/
theorem seg_cf302_1 : checkRounds cf302 12 (checkStartSet cf302) = s_cf302_1 := by
  decide +kernel

/-- The reducibility check of configuration 302 succeeds from its last checkpoint. -/
theorem fin_cf302 : checkFrom 300 cf302 s_cf302_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
