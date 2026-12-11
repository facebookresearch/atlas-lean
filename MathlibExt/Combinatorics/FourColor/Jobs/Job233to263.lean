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
# Reducibility checks for configurations 233 to 263

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
233 to 263 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- Checkpoint 1 of the Kempe closure of configuration 233: the packed trace
set after 12 rounds from `checkStartSet cf233`. -/
def s_cf233_1 : ℕ := nat_eval% (checkRounds cf233 12 (checkStartSet cf233))

/-- Segment 1 of the reducibility check of configuration 233. -/
theorem seg_cf233_1 : checkRounds cf233 12 (checkStartSet cf233) = s_cf233_1 := by
  decide +kernel

/-- The reducibility check of configuration 233 succeeds from its last checkpoint. -/
theorem fin_cf233 : checkFrom 300 cf233 s_cf233_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 234: the packed trace
set after 12 rounds from `checkStartSet cf234`. -/
def s_cf234_1 : ℕ := nat_eval% (checkRounds cf234 12 (checkStartSet cf234))

/-- Segment 1 of the reducibility check of configuration 234. -/
theorem seg_cf234_1 : checkRounds cf234 12 (checkStartSet cf234) = s_cf234_1 := by
  decide +kernel

/-- The reducibility check of configuration 234 succeeds from its last checkpoint. -/
theorem fin_cf234 : checkFrom 300 cf234 s_cf234_1 = true := by
  decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 235: the packed trace
set after 12 rounds from `checkStartSet cf235`. -/
def s_cf235_1 : ℕ := nat_eval% (checkRounds cf235 12 (checkStartSet cf235))

/-- Segment 1 of the reducibility check of configuration 235. -/
theorem seg_cf235_1 : checkRounds cf235 12 (checkStartSet cf235) = s_cf235_1 := by
  decide +kernel

/-- The reducibility check of configuration 235 succeeds from its last checkpoint. -/
theorem fin_cf235 : checkFrom 300 cf235 s_cf235_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 236. -/
theorem chk_cf236 : checkConfig 300 cf236 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 237. -/
theorem chk_cf237 : checkConfig 300 cf237 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 238. -/
theorem chk_cf238 : checkConfig 300 cf238 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 239. -/
theorem chk_cf239 : checkConfig 300 cf239 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 240. -/
theorem chk_cf240 : checkConfig 300 cf240 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 241. -/
theorem chk_cf241 : checkConfig 300 cf241 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 242. -/
theorem chk_cf242 : checkConfig 300 cf242 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 243. -/
theorem chk_cf243 : checkConfig 300 cf243 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 244. -/
theorem chk_cf244 : checkConfig 300 cf244 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 245. -/
theorem chk_cf245 : checkConfig 300 cf245 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 246. -/
theorem chk_cf246 : checkConfig 300 cf246 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 247. -/
theorem chk_cf247 : checkConfig 300 cf247 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 248. -/
theorem chk_cf248 : checkConfig 300 cf248 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 249. -/
theorem chk_cf249 : checkConfig 300 cf249 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 250. -/
theorem chk_cf250 : checkConfig 300 cf250 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 251. -/
theorem chk_cf251 : checkConfig 300 cf251 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 252. -/
theorem chk_cf252 : checkConfig 300 cf252 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 253. -/
theorem chk_cf253 : checkConfig 300 cf253 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 254. -/
theorem chk_cf254 : checkConfig 300 cf254 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 255. -/
theorem chk_cf255 : checkConfig 300 cf255 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 256. -/
theorem chk_cf256 : checkConfig 300 cf256 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 257. -/
theorem chk_cf257 : checkConfig 300 cf257 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 258. -/
theorem chk_cf258 : checkConfig 300 cf258 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 259. -/
theorem chk_cf259 : checkConfig 300 cf259 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 260. -/
theorem chk_cf260 : checkConfig 300 cf260 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 261. -/
theorem chk_cf261 : checkConfig 300 cf261 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 262. -/
theorem chk_cf262 : checkConfig 300 cf262 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 263. -/
theorem chk_cf263 : checkConfig 300 cf263 = true := by decide +kernel

end MetaMathlibExt.FourColor
