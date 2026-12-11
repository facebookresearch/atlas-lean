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
# Reducibility checks for configurations 373 to 417

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
373 to 417 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 373. -/
theorem chk_cf373 : checkConfig 300 cf373 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 374. -/
theorem chk_cf374 : checkConfig 300 cf374 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 375. -/
theorem chk_cf375 : checkConfig 300 cf375 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 376. -/
theorem chk_cf376 : checkConfig 300 cf376 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 377. -/
theorem chk_cf377 : checkConfig 300 cf377 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 378. -/
theorem chk_cf378 : checkConfig 300 cf378 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 379. -/
theorem chk_cf379 : checkConfig 300 cf379 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 380. -/
theorem chk_cf380 : checkConfig 300 cf380 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 381. -/
theorem chk_cf381 : checkConfig 300 cf381 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 382. -/
theorem chk_cf382 : checkConfig 300 cf382 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 383. -/
theorem chk_cf383 : checkConfig 300 cf383 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 384. -/
theorem chk_cf384 : checkConfig 300 cf384 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 385. -/
theorem chk_cf385 : checkConfig 300 cf385 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 386. -/
theorem chk_cf386 : checkConfig 300 cf386 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 387. -/
theorem chk_cf387 : checkConfig 300 cf387 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 388. -/
theorem chk_cf388 : checkConfig 300 cf388 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 389. -/
theorem chk_cf389 : checkConfig 300 cf389 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 390. -/
theorem chk_cf390 : checkConfig 300 cf390 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 391. -/
theorem chk_cf391 : checkConfig 300 cf391 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 392. -/
theorem chk_cf392 : checkConfig 300 cf392 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 393. -/
theorem chk_cf393 : checkConfig 300 cf393 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 394: the packed trace
set after 12 rounds from `checkStartSet cf394`. -/
def s_cf394_1 : ℕ := nat_eval% (checkRounds cf394 12 (checkStartSet cf394))

/-- Segment 1 of the reducibility check of configuration 394. -/
theorem seg_cf394_1 : checkRounds cf394 12 (checkStartSet cf394) = s_cf394_1 := by
  decide +kernel

/-- Checkpoint 2 of the Kempe closure of configuration 394: the packed trace
set after 24 rounds from `checkStartSet cf394`. -/
def s_cf394_2 : ℕ := nat_eval% (checkRounds cf394 12 (s_cf394_1))

/-- Segment 2 of the reducibility check of configuration 394. -/
theorem seg_cf394_2 : checkRounds cf394 12 (s_cf394_1) = s_cf394_2 := by
  decide +kernel

/-- The reducibility check of configuration 394 succeeds from its last checkpoint. -/
theorem fin_cf394 : checkFrom 300 cf394 s_cf394_2 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 395. -/
theorem chk_cf395 : checkConfig 300 cf395 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 396. -/
theorem chk_cf396 : checkConfig 300 cf396 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 397. -/
theorem chk_cf397 : checkConfig 300 cf397 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 398: the packed trace
set after 12 rounds from `checkStartSet cf398`. -/
def s_cf398_1 : ℕ := nat_eval% (checkRounds cf398 12 (checkStartSet cf398))

/-- Segment 1 of the reducibility check of configuration 398. -/
theorem seg_cf398_1 : checkRounds cf398 12 (checkStartSet cf398) = s_cf398_1 := by
  decide +kernel

/-- The reducibility check of configuration 398 succeeds from its last checkpoint. -/
theorem fin_cf398 : checkFrom 300 cf398 s_cf398_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 399: the packed trace
set after 12 rounds from `checkStartSet cf399`. -/
def s_cf399_1 : ℕ := nat_eval% (checkRounds cf399 12 (checkStartSet cf399))

/-- Segment 1 of the reducibility check of configuration 399. -/
theorem seg_cf399_1 : checkRounds cf399 12 (checkStartSet cf399) = s_cf399_1 := by
  decide +kernel

/-- The reducibility check of configuration 399 succeeds from its last checkpoint. -/
theorem fin_cf399 : checkFrom 300 cf399 s_cf399_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 400. -/
theorem chk_cf400 : checkConfig 300 cf400 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 401. -/
theorem chk_cf401 : checkConfig 300 cf401 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 402. -/
theorem chk_cf402 : checkConfig 300 cf402 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 403. -/
theorem chk_cf403 : checkConfig 300 cf403 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 404. -/
theorem chk_cf404 : checkConfig 300 cf404 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 405. -/
theorem chk_cf405 : checkConfig 300 cf405 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 406. -/
theorem chk_cf406 : checkConfig 300 cf406 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 407. -/
theorem chk_cf407 : checkConfig 300 cf407 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 408. -/
theorem chk_cf408 : checkConfig 300 cf408 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 409. -/
theorem chk_cf409 : checkConfig 300 cf409 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 410. -/
theorem chk_cf410 : checkConfig 300 cf410 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 411. -/
theorem chk_cf411 : checkConfig 300 cf411 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 412. -/
theorem chk_cf412 : checkConfig 300 cf412 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 413. -/
theorem chk_cf413 : checkConfig 300 cf413 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 414. -/
theorem chk_cf414 : checkConfig 300 cf414 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 415. -/
theorem chk_cf415 : checkConfig 300 cf415 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 416. -/
theorem chk_cf416 : checkConfig 300 cf416 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 417. -/
theorem chk_cf417 : checkConfig 300 cf417 = true := by decide +kernel

end MetaMathlibExt.FourColor
