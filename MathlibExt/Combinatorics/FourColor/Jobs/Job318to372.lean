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
# Reducibility checks for configurations 318 to 372

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
318 to 372 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 318: the packed trace
set after 12 rounds from `checkStartSet cf318`. -/
def s_cf318_1 : ℕ := nat_eval% (checkRounds cf318 12 (checkStartSet cf318))

/-- Segment 1 of the reducibility check of configuration 318. -/
theorem seg_cf318_1 : checkRounds cf318 12 (checkStartSet cf318) = s_cf318_1 := by
  decide +kernel

/-- The reducibility check of configuration 318 succeeds from its last checkpoint. -/
theorem fin_cf318 : checkFrom 300 cf318 s_cf318_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 319: the packed trace
set after 12 rounds from `checkStartSet cf319`. -/
def s_cf319_1 : ℕ := nat_eval% (checkRounds cf319 12 (checkStartSet cf319))

/-- Segment 1 of the reducibility check of configuration 319. -/
theorem seg_cf319_1 : checkRounds cf319 12 (checkStartSet cf319) = s_cf319_1 := by
  decide +kernel

/-- The reducibility check of configuration 319 succeeds from its last checkpoint. -/
theorem fin_cf319 : checkFrom 300 cf319 s_cf319_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 320: the packed trace
set after 12 rounds from `checkStartSet cf320`. -/
def s_cf320_1 : ℕ := nat_eval% (checkRounds cf320 12 (checkStartSet cf320))

/-- Segment 1 of the reducibility check of configuration 320. -/
theorem seg_cf320_1 : checkRounds cf320 12 (checkStartSet cf320) = s_cf320_1 := by
  decide +kernel

/-- The reducibility check of configuration 320 succeeds from its last checkpoint. -/
theorem fin_cf320 : checkFrom 300 cf320 s_cf320_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 321: the packed trace
set after 12 rounds from `checkStartSet cf321`. -/
def s_cf321_1 : ℕ := nat_eval% (checkRounds cf321 12 (checkStartSet cf321))

/-- Segment 1 of the reducibility check of configuration 321. -/
theorem seg_cf321_1 : checkRounds cf321 12 (checkStartSet cf321) = s_cf321_1 := by
  decide +kernel

/-- The reducibility check of configuration 321 succeeds from its last checkpoint. -/
theorem fin_cf321 : checkFrom 300 cf321 s_cf321_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 322: the packed trace
set after 12 rounds from `checkStartSet cf322`. -/
def s_cf322_1 : ℕ := nat_eval% (checkRounds cf322 12 (checkStartSet cf322))

/-- Segment 1 of the reducibility check of configuration 322. -/
theorem seg_cf322_1 : checkRounds cf322 12 (checkStartSet cf322) = s_cf322_1 := by
  decide +kernel

/-- The reducibility check of configuration 322 succeeds from its last checkpoint. -/
theorem fin_cf322 : checkFrom 300 cf322 s_cf322_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 323. -/
theorem chk_cf323 : checkConfig 300 cf323 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 324. -/
theorem chk_cf324 : checkConfig 300 cf324 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 325. -/
theorem chk_cf325 : checkConfig 300 cf325 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 326. -/
theorem chk_cf326 : checkConfig 300 cf326 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 327. -/
theorem chk_cf327 : checkConfig 300 cf327 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 328. -/
theorem chk_cf328 : checkConfig 300 cf328 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 329. -/
theorem chk_cf329 : checkConfig 300 cf329 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 330. -/
theorem chk_cf330 : checkConfig 300 cf330 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 331. -/
theorem chk_cf331 : checkConfig 300 cf331 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 332. -/
theorem chk_cf332 : checkConfig 300 cf332 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 333. -/
theorem chk_cf333 : checkConfig 300 cf333 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 334. -/
theorem chk_cf334 : checkConfig 300 cf334 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 335. -/
theorem chk_cf335 : checkConfig 300 cf335 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 336. -/
theorem chk_cf336 : checkConfig 300 cf336 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 337. -/
theorem chk_cf337 : checkConfig 300 cf337 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 338. -/
theorem chk_cf338 : checkConfig 300 cf338 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 339. -/
theorem chk_cf339 : checkConfig 300 cf339 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 340. -/
theorem chk_cf340 : checkConfig 300 cf340 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 341. -/
theorem chk_cf341 : checkConfig 300 cf341 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 342. -/
theorem chk_cf342 : checkConfig 300 cf342 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 343. -/
theorem chk_cf343 : checkConfig 300 cf343 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 344. -/
theorem chk_cf344 : checkConfig 300 cf344 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 345. -/
theorem chk_cf345 : checkConfig 300 cf345 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 346. -/
theorem chk_cf346 : checkConfig 300 cf346 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 347. -/
theorem chk_cf347 : checkConfig 300 cf347 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 348. -/
theorem chk_cf348 : checkConfig 300 cf348 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 349. -/
theorem chk_cf349 : checkConfig 300 cf349 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 350. -/
theorem chk_cf350 : checkConfig 300 cf350 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 351. -/
theorem chk_cf351 : checkConfig 300 cf351 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 352. -/
theorem chk_cf352 : checkConfig 300 cf352 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 353. -/
theorem chk_cf353 : checkConfig 300 cf353 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 354. -/
theorem chk_cf354 : checkConfig 300 cf354 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 355. -/
theorem chk_cf355 : checkConfig 300 cf355 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 356. -/
theorem chk_cf356 : checkConfig 300 cf356 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 357. -/
theorem chk_cf357 : checkConfig 300 cf357 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 358. -/
theorem chk_cf358 : checkConfig 300 cf358 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 359. -/
theorem chk_cf359 : checkConfig 300 cf359 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 360. -/
theorem chk_cf360 : checkConfig 300 cf360 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 361. -/
theorem chk_cf361 : checkConfig 300 cf361 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 362. -/
theorem chk_cf362 : checkConfig 300 cf362 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 363. -/
theorem chk_cf363 : checkConfig 300 cf363 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 364. -/
theorem chk_cf364 : checkConfig 300 cf364 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 365. -/
theorem chk_cf365 : checkConfig 300 cf365 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 366. -/
theorem chk_cf366 : checkConfig 300 cf366 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 367. -/
theorem chk_cf367 : checkConfig 300 cf367 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 368. -/
theorem chk_cf368 : checkConfig 300 cf368 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 369. -/
theorem chk_cf369 : checkConfig 300 cf369 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 370. -/
theorem chk_cf370 : checkConfig 300 cf370 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 371. -/
theorem chk_cf371 : checkConfig 300 cf371 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 372. -/
theorem chk_cf372 : checkConfig 300 cf372 = true := by decide +kernel

end MetaMathlibExt.FourColor
