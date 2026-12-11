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
# Reducibility checks for configurations 192 to 215

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor,
files `job*.v`): the bit-parallel reducibility check succeeds on configurations
192 to 215 of `theConfigs`, one kernel evaluation per declaration. A configuration
whose Kempe closure is long is checked in segments: `seg_cfNNN_i` proves each step
from one checkpoint to the next, and `fin_cfNNN` finishes from the last one.

## Main results

* `chk_cfNNN`: `checkConfig 300 cfNNN = true`, for the configurations checked at once.
* `seg_cfNNN_i`, `fin_cfNNN`: the segmented checks of the other configurations.
-/

set_option Elab.async false

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The reducibility check succeeds on configuration 192. -/
theorem chk_cf192 : checkConfig 300 cf192 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 193. -/
theorem chk_cf193 : checkConfig 300 cf193 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 194. -/
theorem chk_cf194 : checkConfig 300 cf194 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 195. -/
theorem chk_cf195 : checkConfig 300 cf195 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 196. -/
theorem chk_cf196 : checkConfig 300 cf196 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 197. -/
theorem chk_cf197 : checkConfig 300 cf197 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 198. -/
theorem chk_cf198 : checkConfig 300 cf198 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 199. -/
theorem chk_cf199 : checkConfig 300 cf199 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 200. -/
theorem chk_cf200 : checkConfig 300 cf200 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 201. -/
theorem chk_cf201 : checkConfig 300 cf201 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 202. -/
theorem chk_cf202 : checkConfig 300 cf202 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 203: the packed trace
set after 12 rounds from `checkStartSet cf203`. -/
def s_cf203_1 : ℕ := nat_eval% (checkRounds cf203 12 (checkStartSet cf203))

/-- Segment 1 of the reducibility check of configuration 203. -/
theorem seg_cf203_1 : checkRounds cf203 12 (checkStartSet cf203) = s_cf203_1 := by
  decide +kernel

/-- The reducibility check of configuration 203 succeeds from its last checkpoint. -/
theorem fin_cf203 : checkFrom 300 cf203 s_cf203_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 204. -/
theorem chk_cf204 : checkConfig 300 cf204 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 205. -/
theorem chk_cf205 : checkConfig 300 cf205 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 206. -/
theorem chk_cf206 : checkConfig 300 cf206 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 207: the packed trace
set after 12 rounds from `checkStartSet cf207`. -/
def s_cf207_1 : ℕ := nat_eval% (checkRounds cf207 12 (checkStartSet cf207))

/-- Segment 1 of the reducibility check of configuration 207. -/
theorem seg_cf207_1 : checkRounds cf207 12 (checkStartSet cf207) = s_cf207_1 := by
  decide +kernel

/-- The reducibility check of configuration 207 succeeds from its last checkpoint. -/
theorem fin_cf207 : checkFrom 300 cf207 s_cf207_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 208. -/
theorem chk_cf208 : checkConfig 300 cf208 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 209. -/
theorem chk_cf209 : checkConfig 300 cf209 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 210. -/
theorem chk_cf210 : checkConfig 300 cf210 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 211. -/
theorem chk_cf211 : checkConfig 300 cf211 = true := by decide +kernel

/-- The reducibility check succeeds on configuration 212. -/
theorem chk_cf212 : checkConfig 300 cf212 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 213: the packed trace
set after 12 rounds from `checkStartSet cf213`. -/
def s_cf213_1 : ℕ := nat_eval% (checkRounds cf213 12 (checkStartSet cf213))

/-- Segment 1 of the reducibility check of configuration 213. -/
theorem seg_cf213_1 : checkRounds cf213 12 (checkStartSet cf213) = s_cf213_1 := by
  decide +kernel

/-- The reducibility check of configuration 213 succeeds from its last checkpoint. -/
theorem fin_cf213 : checkFrom 300 cf213 s_cf213_1 = true := by
  decide +kernel

/-- The reducibility check succeeds on configuration 214. -/
theorem chk_cf214 : checkConfig 300 cf214 = true := by decide +kernel

/-- Checkpoint 1 of the Kempe closure of configuration 215: the packed trace
set after 12 rounds from `checkStartSet cf215`. -/
def s_cf215_1 : ℕ := nat_eval% (checkRounds cf215 12 (checkStartSet cf215))

/-- Segment 1 of the reducibility check of configuration 215. -/
theorem seg_cf215_1 : checkRounds cf215 12 (checkStartSet cf215) = s_cf215_1 := by
  decide +kernel

/-- The reducibility check of configuration 215 succeeds from its last checkpoint. -/
theorem fin_cf215 : checkFrom 300 cf215 s_cf215_1 = true := by
  decide +kernel

end MetaMathlibExt.FourColor
