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
# Reducibility checks for configurations 303 to 317

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
303 to 317 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 303: the packed trace
set after 12 rounds from `checkStartSet cf303`. -/
def s_cf303_1 : ℕ := nat_eval% (checkRounds cf303 12 (checkStartSet cf303))

/-- Segment 1 of the reducibility check of configuration 303. -/
theorem seg_cf303_1 : checkRounds cf303 12 (checkStartSet cf303) = s_cf303_1 := by
  decide +kernel

/-- The reducibility check of configuration 303 succeeds from its last checkpoint. -/
theorem fin_cf303 : checkFrom 300 cf303 s_cf303_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 304: the packed trace
set after 12 rounds from `checkStartSet cf304`. -/
def s_cf304_1 : ℕ := nat_eval% (checkRounds cf304 12 (checkStartSet cf304))

/-- Segment 1 of the reducibility check of configuration 304. -/
theorem seg_cf304_1 : checkRounds cf304 12 (checkStartSet cf304) = s_cf304_1 := by
  decide +kernel

/-- The reducibility check of configuration 304 succeeds from its last checkpoint. -/
theorem fin_cf304 : checkFrom 300 cf304 s_cf304_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 305. -/
theorem chk_cf305 : checkConfig 300 cf305 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 306. -/
theorem chk_cf306 : checkConfig 300 cf306 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 307. -/
theorem chk_cf307 : checkConfig 300 cf307 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 308: the packed trace
set after 12 rounds from `checkStartSet cf308`. -/
def s_cf308_1 : ℕ := nat_eval% (checkRounds cf308 12 (checkStartSet cf308))

/-- Segment 1 of the reducibility check of configuration 308. -/
theorem seg_cf308_1 : checkRounds cf308 12 (checkStartSet cf308) = s_cf308_1 := by
  decide +kernel

/-- The reducibility check of configuration 308 succeeds from its last checkpoint. -/
theorem fin_cf308 : checkFrom 300 cf308 s_cf308_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 309: the packed trace
set after 12 rounds from `checkStartSet cf309`. -/
def s_cf309_1 : ℕ := nat_eval% (checkRounds cf309 12 (checkStartSet cf309))

/-- Segment 1 of the reducibility check of configuration 309. -/
theorem seg_cf309_1 : checkRounds cf309 12 (checkStartSet cf309) = s_cf309_1 := by
  decide +kernel

/-- The reducibility check of configuration 309 succeeds from its last checkpoint. -/
theorem fin_cf309 : checkFrom 300 cf309 s_cf309_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 310: the packed trace
set after 12 rounds from `checkStartSet cf310`. -/
def s_cf310_1 : ℕ := nat_eval% (checkRounds cf310 12 (checkStartSet cf310))

/-- Segment 1 of the reducibility check of configuration 310. -/
theorem seg_cf310_1 : checkRounds cf310 12 (checkStartSet cf310) = s_cf310_1 := by
  decide +kernel

/-- The reducibility check of configuration 310 succeeds from its last checkpoint. -/
theorem fin_cf310 : checkFrom 300 cf310 s_cf310_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 311. -/
theorem chk_cf311 : checkConfig 300 cf311 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 312. -/
theorem chk_cf312 : checkConfig 300 cf312 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 313. -/
theorem chk_cf313 : checkConfig 300 cf313 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 314. -/
theorem chk_cf314 : checkConfig 300 cf314 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 315. -/
theorem chk_cf315 : checkConfig 300 cf315 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 316. -/
theorem chk_cf316 : checkConfig 300 cf316 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 317. -/
theorem chk_cf317 : checkConfig 300 cf317 = true := by decide +kernel

end MetaMathlibExt.FourColor
