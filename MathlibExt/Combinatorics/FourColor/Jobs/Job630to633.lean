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
# Reducibility checks for configurations 630 to 633

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
630 to 633 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 630: the packed trace
set after 12 rounds from `checkStartSet cf630`. -/
def s_cf630_1 : ℕ := nat_eval% (checkRounds cf630 12 (checkStartSet cf630))

/-- Segment 1 of the reducibility check of configuration 630. -/
theorem seg_cf630_1 : checkRounds cf630 12 (checkStartSet cf630) = s_cf630_1 := by
  decide +kernel

/-- The reducibility check of configuration 630 succeeds from its last checkpoint. -/
theorem fin_cf630 : checkFrom 300 cf630 s_cf630_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 631. -/
theorem chk_cf631 : checkConfig 300 cf631 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 632. -/
theorem chk_cf632 : checkConfig 300 cf632 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 633. -/
theorem chk_cf633 : checkConfig 300 cf633 = true := by decide +kernel

end MetaMathlibExt.FourColor
