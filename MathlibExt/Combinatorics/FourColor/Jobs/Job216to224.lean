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
# Reducibility checks for configurations 216 to 224

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
216 to 224 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 216: the packed trace
set after 12 rounds from `checkStartSet cf216`. -/
def s_cf216_1 : ℕ := nat_eval% (checkRounds cf216 12 (checkStartSet cf216))

/-- Segment 1 of the reducibility check of configuration 216. -/
theorem seg_cf216_1 : checkRounds cf216 12 (checkStartSet cf216) = s_cf216_1 := by
  decide +kernel

/-- The reducibility check of configuration 216 succeeds from its last checkpoint. -/
theorem fin_cf216 : checkFrom 300 cf216 s_cf216_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 217: the packed trace
set after 12 rounds from `checkStartSet cf217`. -/
def s_cf217_1 : ℕ := nat_eval% (checkRounds cf217 12 (checkStartSet cf217))

/-- Segment 1 of the reducibility check of configuration 217. -/
theorem seg_cf217_1 : checkRounds cf217 12 (checkStartSet cf217) = s_cf217_1 := by
  decide +kernel

/-- The reducibility check of configuration 217 succeeds from its last checkpoint. -/
theorem fin_cf217 : checkFrom 300 cf217 s_cf217_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 218. -/
theorem chk_cf218 : checkConfig 300 cf218 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 219: the packed trace
set after 12 rounds from `checkStartSet cf219`. -/
def s_cf219_1 : ℕ := nat_eval% (checkRounds cf219 12 (checkStartSet cf219))

/-- Segment 1 of the reducibility check of configuration 219. -/
theorem seg_cf219_1 : checkRounds cf219 12 (checkStartSet cf219) = s_cf219_1 := by
  decide +kernel

/-- Checkpoint 2 of the Kempe closure of configuration 219: the packed trace
set after 24 rounds from `checkStartSet cf219`. -/
def s_cf219_2 : ℕ := nat_eval% (checkRounds cf219 12 (s_cf219_1))

/-- Segment 2 of the reducibility check of configuration 219. -/
theorem seg_cf219_2 : checkRounds cf219 12 (s_cf219_1) = s_cf219_2 := by
  decide +kernel

/-- The reducibility check of configuration 219 succeeds from its last checkpoint. -/
theorem fin_cf219 : checkFrom 300 cf219 s_cf219_2 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 220. -/
theorem chk_cf220 : checkConfig 300 cf220 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 221: the packed trace
set after 12 rounds from `checkStartSet cf221`. -/
def s_cf221_1 : ℕ := nat_eval% (checkRounds cf221 12 (checkStartSet cf221))

/-- Segment 1 of the reducibility check of configuration 221. -/
theorem seg_cf221_1 : checkRounds cf221 12 (checkStartSet cf221) = s_cf221_1 := by
  decide +kernel

/-- The reducibility check of configuration 221 succeeds from its last checkpoint. -/
theorem fin_cf221 : checkFrom 300 cf221 s_cf221_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 222: the packed trace
set after 12 rounds from `checkStartSet cf222`. -/
def s_cf222_1 : ℕ := nat_eval% (checkRounds cf222 12 (checkStartSet cf222))

/-- Segment 1 of the reducibility check of configuration 222. -/
theorem seg_cf222_1 : checkRounds cf222 12 (checkStartSet cf222) = s_cf222_1 := by
  decide +kernel

/-- The reducibility check of configuration 222 succeeds from its last checkpoint. -/
theorem fin_cf222 : checkFrom 300 cf222 s_cf222_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 223: the packed trace
set after 12 rounds from `checkStartSet cf223`. -/
def s_cf223_1 : ℕ := nat_eval% (checkRounds cf223 12 (checkStartSet cf223))

/-- Segment 1 of the reducibility check of configuration 223. -/
theorem seg_cf223_1 : checkRounds cf223 12 (checkStartSet cf223) = s_cf223_1 := by
  decide +kernel

/-- The reducibility check of configuration 223 succeeds from its last checkpoint. -/
theorem fin_cf223 : checkFrom 300 cf223 s_cf223_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 224: the packed trace
set after 12 rounds from `checkStartSet cf224`. -/
def s_cf224_1 : ℕ := nat_eval% (checkRounds cf224 12 (checkStartSet cf224))

/-- Segment 1 of the reducibility check of configuration 224. -/
theorem seg_cf224_1 : checkRounds cf224 12 (checkStartSet cf224) = s_cf224_1 := by
  decide +kernel

/-- The reducibility check of configuration 224 succeeds from its last checkpoint. -/
theorem fin_cf224 : checkFrom 300 cf224 s_cf224_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
