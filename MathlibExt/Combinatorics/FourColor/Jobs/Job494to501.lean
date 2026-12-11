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
# Reducibility checks for configurations 494 to 501

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
494 to 501 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 494: the packed trace
set after 12 rounds from `checkStartSet cf494`. -/
def s_cf494_1 : ℕ := nat_eval% (checkRounds cf494 12 (checkStartSet cf494))

/-- Segment 1 of the reducibility check of configuration 494. -/
theorem seg_cf494_1 : checkRounds cf494 12 (checkStartSet cf494) = s_cf494_1 := by
  decide +kernel

/-- The reducibility check of configuration 494 succeeds from its last checkpoint. -/
theorem fin_cf494 : checkFrom 300 cf494 s_cf494_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 495: the packed trace
set after 12 rounds from `checkStartSet cf495`. -/
def s_cf495_1 : ℕ := nat_eval% (checkRounds cf495 12 (checkStartSet cf495))

/-- Segment 1 of the reducibility check of configuration 495. -/
theorem seg_cf495_1 : checkRounds cf495 12 (checkStartSet cf495) = s_cf495_1 := by
  decide +kernel

/-- The reducibility check of configuration 495 succeeds from its last checkpoint. -/
theorem fin_cf495 : checkFrom 300 cf495 s_cf495_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 496: the packed trace
set after 12 rounds from `checkStartSet cf496`. -/
def s_cf496_1 : ℕ := nat_eval% (checkRounds cf496 12 (checkStartSet cf496))

/-- Segment 1 of the reducibility check of configuration 496. -/
theorem seg_cf496_1 : checkRounds cf496 12 (checkStartSet cf496) = s_cf496_1 := by
  decide +kernel

/-- The reducibility check of configuration 496 succeeds from its last checkpoint. -/
theorem fin_cf496 : checkFrom 300 cf496 s_cf496_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 497: the packed trace
set after 12 rounds from `checkStartSet cf497`. -/
def s_cf497_1 : ℕ := nat_eval% (checkRounds cf497 12 (checkStartSet cf497))

/-- Segment 1 of the reducibility check of configuration 497. -/
theorem seg_cf497_1 : checkRounds cf497 12 (checkStartSet cf497) = s_cf497_1 := by
  decide +kernel

/-- The reducibility check of configuration 497 succeeds from its last checkpoint. -/
theorem fin_cf497 : checkFrom 300 cf497 s_cf497_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 498: the packed trace
set after 12 rounds from `checkStartSet cf498`. -/
def s_cf498_1 : ℕ := nat_eval% (checkRounds cf498 12 (checkStartSet cf498))

/-- Segment 1 of the reducibility check of configuration 498. -/
theorem seg_cf498_1 : checkRounds cf498 12 (checkStartSet cf498) = s_cf498_1 := by
  decide +kernel

/-- The reducibility check of configuration 498 succeeds from its last checkpoint. -/
theorem fin_cf498 : checkFrom 300 cf498 s_cf498_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 499: the packed trace
set after 12 rounds from `checkStartSet cf499`. -/
def s_cf499_1 : ℕ := nat_eval% (checkRounds cf499 12 (checkStartSet cf499))

/-- Segment 1 of the reducibility check of configuration 499. -/
theorem seg_cf499_1 : checkRounds cf499 12 (checkStartSet cf499) = s_cf499_1 := by
  decide +kernel

/-- The reducibility check of configuration 499 succeeds from its last checkpoint. -/
theorem fin_cf499 : checkFrom 300 cf499 s_cf499_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 500: the packed trace
set after 12 rounds from `checkStartSet cf500`. -/
def s_cf500_1 : ℕ := nat_eval% (checkRounds cf500 12 (checkStartSet cf500))

/-- Segment 1 of the reducibility check of configuration 500. -/
theorem seg_cf500_1 : checkRounds cf500 12 (checkStartSet cf500) = s_cf500_1 := by
  decide +kernel

/-- The reducibility check of configuration 500 succeeds from its last checkpoint. -/
theorem fin_cf500 : checkFrom 300 cf500 s_cf500_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 501: the packed trace
set after 12 rounds from `checkStartSet cf501`. -/
def s_cf501_1 : ℕ := nat_eval% (checkRounds cf501 12 (checkStartSet cf501))

/-- Segment 1 of the reducibility check of configuration 501. -/
theorem seg_cf501_1 : checkRounds cf501 12 (checkStartSet cf501) = s_cf501_1 := by
  decide +kernel

/-- The reducibility check of configuration 501 succeeds from its last checkpoint. -/
theorem fin_cf501 : checkFrom 300 cf501 s_cf501_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
