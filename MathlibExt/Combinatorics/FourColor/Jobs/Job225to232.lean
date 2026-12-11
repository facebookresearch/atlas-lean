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
# Reducibility checks for configurations 225 to 232

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
225 to 232 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 225: the packed trace
set after 12 rounds from `checkStartSet cf225`. -/
def s_cf225_1 : ℕ := nat_eval% (checkRounds cf225 12 (checkStartSet cf225))

/-- Segment 1 of the reducibility check of configuration 225. -/
theorem seg_cf225_1 : checkRounds cf225 12 (checkStartSet cf225) = s_cf225_1 := by
  decide +kernel

/-- The reducibility check of configuration 225 succeeds from its last checkpoint. -/
theorem fin_cf225 : checkFrom 300 cf225 s_cf225_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 226: the packed trace
set after 12 rounds from `checkStartSet cf226`. -/
def s_cf226_1 : ℕ := nat_eval% (checkRounds cf226 12 (checkStartSet cf226))

/-- Segment 1 of the reducibility check of configuration 226. -/
theorem seg_cf226_1 : checkRounds cf226 12 (checkStartSet cf226) = s_cf226_1 := by
  decide +kernel

/-- The reducibility check of configuration 226 succeeds from its last checkpoint. -/
theorem fin_cf226 : checkFrom 300 cf226 s_cf226_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 227: the packed trace
set after 12 rounds from `checkStartSet cf227`. -/
def s_cf227_1 : ℕ := nat_eval% (checkRounds cf227 12 (checkStartSet cf227))

/-- Segment 1 of the reducibility check of configuration 227. -/
theorem seg_cf227_1 : checkRounds cf227 12 (checkStartSet cf227) = s_cf227_1 := by
  decide +kernel

/-- The reducibility check of configuration 227 succeeds from its last checkpoint. -/
theorem fin_cf227 : checkFrom 300 cf227 s_cf227_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 228: the packed trace
set after 12 rounds from `checkStartSet cf228`. -/
def s_cf228_1 : ℕ := nat_eval% (checkRounds cf228 12 (checkStartSet cf228))

/-- Segment 1 of the reducibility check of configuration 228. -/
theorem seg_cf228_1 : checkRounds cf228 12 (checkStartSet cf228) = s_cf228_1 := by
  decide +kernel

/-- The reducibility check of configuration 228 succeeds from its last checkpoint. -/
theorem fin_cf228 : checkFrom 300 cf228 s_cf228_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 229: the packed trace
set after 12 rounds from `checkStartSet cf229`. -/
def s_cf229_1 : ℕ := nat_eval% (checkRounds cf229 12 (checkStartSet cf229))

/-- Segment 1 of the reducibility check of configuration 229. -/
theorem seg_cf229_1 : checkRounds cf229 12 (checkStartSet cf229) = s_cf229_1 := by
  decide +kernel

/-- The reducibility check of configuration 229 succeeds from its last checkpoint. -/
theorem fin_cf229 : checkFrom 300 cf229 s_cf229_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 230: the packed trace
set after 12 rounds from `checkStartSet cf230`. -/
def s_cf230_1 : ℕ := nat_eval% (checkRounds cf230 12 (checkStartSet cf230))

/-- Segment 1 of the reducibility check of configuration 230. -/
theorem seg_cf230_1 : checkRounds cf230 12 (checkStartSet cf230) = s_cf230_1 := by
  decide +kernel

/-- The reducibility check of configuration 230 succeeds from its last checkpoint. -/
theorem fin_cf230 : checkFrom 300 cf230 s_cf230_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 231: the packed trace
set after 12 rounds from `checkStartSet cf231`. -/
def s_cf231_1 : ℕ := nat_eval% (checkRounds cf231 12 (checkStartSet cf231))

/-- Segment 1 of the reducibility check of configuration 231. -/
theorem seg_cf231_1 : checkRounds cf231 12 (checkStartSet cf231) = s_cf231_1 := by
  decide +kernel

/-- The reducibility check of configuration 231 succeeds from its last checkpoint. -/
theorem fin_cf231 : checkFrom 300 cf231 s_cf231_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 232: the packed trace
set after 12 rounds from `checkStartSet cf232`. -/
def s_cf232_1 : ℕ := nat_eval% (checkRounds cf232 12 (checkStartSet cf232))

/-- Segment 1 of the reducibility check of configuration 232. -/
theorem seg_cf232_1 : checkRounds cf232 12 (checkStartSet cf232) = s_cf232_1 := by
  decide +kernel

/-- The reducibility check of configuration 232 succeeds from its last checkpoint. -/
theorem fin_cf232 : checkFrom 300 cf232 s_cf232_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
