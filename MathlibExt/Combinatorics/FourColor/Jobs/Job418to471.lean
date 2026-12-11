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
# Reducibility checks for configurations 418 to 471

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
418 to 471 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 418. -/
theorem chk_cf418 : checkConfig 300 cf418 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 419. -/
theorem chk_cf419 : checkConfig 300 cf419 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 420. -/
theorem chk_cf420 : checkConfig 300 cf420 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 421. -/
theorem chk_cf421 : checkConfig 300 cf421 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 422. -/
theorem chk_cf422 : checkConfig 300 cf422 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 423. -/
theorem chk_cf423 : checkConfig 300 cf423 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 424. -/
theorem chk_cf424 : checkConfig 300 cf424 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 425. -/
theorem chk_cf425 : checkConfig 300 cf425 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 426. -/
theorem chk_cf426 : checkConfig 300 cf426 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 427. -/
theorem chk_cf427 : checkConfig 300 cf427 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 428. -/
theorem chk_cf428 : checkConfig 300 cf428 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 429. -/
theorem chk_cf429 : checkConfig 300 cf429 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 430. -/
theorem chk_cf430 : checkConfig 300 cf430 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 431. -/
theorem chk_cf431 : checkConfig 300 cf431 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 432. -/
theorem chk_cf432 : checkConfig 300 cf432 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 433. -/
theorem chk_cf433 : checkConfig 300 cf433 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 434. -/
theorem chk_cf434 : checkConfig 300 cf434 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 435. -/
theorem chk_cf435 : checkConfig 300 cf435 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 436. -/
theorem chk_cf436 : checkConfig 300 cf436 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 437. -/
theorem chk_cf437 : checkConfig 300 cf437 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 438. -/
theorem chk_cf438 : checkConfig 300 cf438 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 439. -/
theorem chk_cf439 : checkConfig 300 cf439 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 440. -/
theorem chk_cf440 : checkConfig 300 cf440 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 441. -/
theorem chk_cf441 : checkConfig 300 cf441 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 442. -/
theorem chk_cf442 : checkConfig 300 cf442 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 443. -/
theorem chk_cf443 : checkConfig 300 cf443 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 444. -/
theorem chk_cf444 : checkConfig 300 cf444 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 445. -/
theorem chk_cf445 : checkConfig 300 cf445 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 446. -/
theorem chk_cf446 : checkConfig 300 cf446 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 447. -/
theorem chk_cf447 : checkConfig 300 cf447 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 448. -/
theorem chk_cf448 : checkConfig 300 cf448 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 449. -/
theorem chk_cf449 : checkConfig 300 cf449 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 450. -/
theorem chk_cf450 : checkConfig 300 cf450 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 451. -/
theorem chk_cf451 : checkConfig 300 cf451 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 452. -/
theorem chk_cf452 : checkConfig 300 cf452 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 453. -/
theorem chk_cf453 : checkConfig 300 cf453 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 454. -/
theorem chk_cf454 : checkConfig 300 cf454 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 455. -/
theorem chk_cf455 : checkConfig 300 cf455 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 456. -/
theorem chk_cf456 : checkConfig 300 cf456 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 457. -/
theorem chk_cf457 : checkConfig 300 cf457 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 458. -/
theorem chk_cf458 : checkConfig 300 cf458 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 459. -/
theorem chk_cf459 : checkConfig 300 cf459 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 460. -/
theorem chk_cf460 : checkConfig 300 cf460 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 461. -/
theorem chk_cf461 : checkConfig 300 cf461 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 462. -/
theorem chk_cf462 : checkConfig 300 cf462 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 463. -/
theorem chk_cf463 : checkConfig 300 cf463 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 464. -/
theorem chk_cf464 : checkConfig 300 cf464 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 465. -/
theorem chk_cf465 : checkConfig 300 cf465 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 466. -/
theorem chk_cf466 : checkConfig 300 cf466 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 467. -/
theorem chk_cf467 : checkConfig 300 cf467 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 468. -/
theorem chk_cf468 : checkConfig 300 cf468 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 469. -/
theorem chk_cf469 : checkConfig 300 cf469 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 470. -/
theorem chk_cf470 : checkConfig 300 cf470 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 471. -/
theorem chk_cf471 : checkConfig 300 cf471 = true := by decide +kernel

end MetaMathlibExt.FourColor
