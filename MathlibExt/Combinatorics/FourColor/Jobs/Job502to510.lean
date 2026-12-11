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
# Reducibility checks for configurations 502 to 510

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
502 to 510 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 502: the packed trace
set after 12 rounds from `checkStartSet cf502`. -/
def s_cf502_1 : ℕ := nat_eval% (checkRounds cf502 12 (checkStartSet cf502))

/-- Segment 1 of the reducibility check of configuration 502. -/
theorem seg_cf502_1 : checkRounds cf502 12 (checkStartSet cf502) = s_cf502_1 := by
  decide +kernel

/-- The reducibility check of configuration 502 succeeds from its last checkpoint. -/
theorem fin_cf502 : checkFrom 300 cf502 s_cf502_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 503: the packed trace
set after 12 rounds from `checkStartSet cf503`. -/
def s_cf503_1 : ℕ := nat_eval% (checkRounds cf503 12 (checkStartSet cf503))

/-- Segment 1 of the reducibility check of configuration 503. -/
theorem seg_cf503_1 : checkRounds cf503 12 (checkStartSet cf503) = s_cf503_1 := by
  decide +kernel

/-- The reducibility check of configuration 503 succeeds from its last checkpoint. -/
theorem fin_cf503 : checkFrom 300 cf503 s_cf503_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 504: the packed trace
set after 12 rounds from `checkStartSet cf504`. -/
def s_cf504_1 : ℕ := nat_eval% (checkRounds cf504 12 (checkStartSet cf504))

/-- Segment 1 of the reducibility check of configuration 504. -/
theorem seg_cf504_1 : checkRounds cf504 12 (checkStartSet cf504) = s_cf504_1 := by
  decide +kernel

/-- The reducibility check of configuration 504 succeeds from its last checkpoint. -/
theorem fin_cf504 : checkFrom 300 cf504 s_cf504_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 505: the packed trace
set after 12 rounds from `checkStartSet cf505`. -/
def s_cf505_1 : ℕ := nat_eval% (checkRounds cf505 12 (checkStartSet cf505))

/-- Segment 1 of the reducibility check of configuration 505. -/
theorem seg_cf505_1 : checkRounds cf505 12 (checkStartSet cf505) = s_cf505_1 := by
  decide +kernel

/-- The reducibility check of configuration 505 succeeds from its last checkpoint. -/
theorem fin_cf505 : checkFrom 300 cf505 s_cf505_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 506: the packed trace
set after 12 rounds from `checkStartSet cf506`. -/
def s_cf506_1 : ℕ := nat_eval% (checkRounds cf506 12 (checkStartSet cf506))

/-- Segment 1 of the reducibility check of configuration 506. -/
theorem seg_cf506_1 : checkRounds cf506 12 (checkStartSet cf506) = s_cf506_1 := by
  decide +kernel

/-- The reducibility check of configuration 506 succeeds from its last checkpoint. -/
theorem fin_cf506 : checkFrom 300 cf506 s_cf506_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 507: the packed trace
set after 12 rounds from `checkStartSet cf507`. -/
def s_cf507_1 : ℕ := nat_eval% (checkRounds cf507 12 (checkStartSet cf507))

/-- Segment 1 of the reducibility check of configuration 507. -/
theorem seg_cf507_1 : checkRounds cf507 12 (checkStartSet cf507) = s_cf507_1 := by
  decide +kernel

/-- The reducibility check of configuration 507 succeeds from its last checkpoint. -/
theorem fin_cf507 : checkFrom 300 cf507 s_cf507_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 508. -/
theorem chk_cf508 : checkConfig 300 cf508 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 509: the packed trace
set after 12 rounds from `checkStartSet cf509`. -/
def s_cf509_1 : ℕ := nat_eval% (checkRounds cf509 12 (checkStartSet cf509))

/-- Segment 1 of the reducibility check of configuration 509. -/
theorem seg_cf509_1 : checkRounds cf509 12 (checkStartSet cf509) = s_cf509_1 := by
  decide +kernel

/-- The reducibility check of configuration 509 succeeds from its last checkpoint. -/
theorem fin_cf509 : checkFrom 300 cf509 s_cf509_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 510: the packed trace
set after 12 rounds from `checkStartSet cf510`. -/
def s_cf510_1 : ℕ := nat_eval% (checkRounds cf510 12 (checkStartSet cf510))

/-- Segment 1 of the reducibility check of configuration 510. -/
theorem seg_cf510_1 : checkRounds cf510 12 (checkStartSet cf510) = s_cf510_1 := by
  decide +kernel

/-- The reducibility check of configuration 510 succeeds from its last checkpoint. -/
theorem fin_cf510 : checkFrom 300 cf510 s_cf510_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
