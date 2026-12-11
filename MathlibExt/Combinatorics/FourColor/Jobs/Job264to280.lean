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
# Reducibility checks for configurations 264 to 280

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
264 to 280 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 264. -/
theorem chk_cf264 : checkConfig 300 cf264 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 265. -/
theorem chk_cf265 : checkConfig 300 cf265 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 266. -/
theorem chk_cf266 : checkConfig 300 cf266 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 267. -/
theorem chk_cf267 : checkConfig 300 cf267 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 268. -/
theorem chk_cf268 : checkConfig 300 cf268 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 269. -/
theorem chk_cf269 : checkConfig 300 cf269 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 270: the packed trace
set after 12 rounds from `checkStartSet cf270`. -/
def s_cf270_1 : ℕ := nat_eval% (checkRounds cf270 12 (checkStartSet cf270))

/-- Segment 1 of the reducibility check of configuration 270. -/
theorem seg_cf270_1 : checkRounds cf270 12 (checkStartSet cf270) = s_cf270_1 := by
  decide +kernel

/-- The reducibility check of configuration 270 succeeds from its last checkpoint. -/
theorem fin_cf270 : checkFrom 300 cf270 s_cf270_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 271. -/
theorem chk_cf271 : checkConfig 300 cf271 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 272. -/
theorem chk_cf272 : checkConfig 300 cf272 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 273. -/
theorem chk_cf273 : checkConfig 300 cf273 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 274. -/
theorem chk_cf274 : checkConfig 300 cf274 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 275. -/
theorem chk_cf275 : checkConfig 300 cf275 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 276. -/
theorem chk_cf276 : checkConfig 300 cf276 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 277. -/
theorem chk_cf277 : checkConfig 300 cf277 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 278: the packed trace
set after 12 rounds from `checkStartSet cf278`. -/
def s_cf278_1 : ℕ := nat_eval% (checkRounds cf278 12 (checkStartSet cf278))

/-- Segment 1 of the reducibility check of configuration 278. -/
theorem seg_cf278_1 : checkRounds cf278 12 (checkStartSet cf278) = s_cf278_1 := by
  decide +kernel

/-- The reducibility check of configuration 278 succeeds from its last checkpoint. -/
theorem fin_cf278 : checkFrom 300 cf278 s_cf278_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 279: the packed trace
set after 12 rounds from `checkStartSet cf279`. -/
def s_cf279_1 : ℕ := nat_eval% (checkRounds cf279 12 (checkStartSet cf279))

/-- Segment 1 of the reducibility check of configuration 279. -/
theorem seg_cf279_1 : checkRounds cf279 12 (checkStartSet cf279) = s_cf279_1 := by
  decide +kernel

/-- The reducibility check of configuration 279 succeeds from its last checkpoint. -/
theorem fin_cf279 : checkFrom 300 cf279 s_cf279_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 280. -/
theorem chk_cf280 : checkConfig 300 cf280 = true := by decide +kernel

end MetaMathlibExt.FourColor
