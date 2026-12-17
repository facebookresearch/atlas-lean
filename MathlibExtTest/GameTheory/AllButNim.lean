/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AllButNim
import Mathlib.Tactic.NormNum

/-!
**A second exclusion can change the mex.** With heap size $6$ and first exclusion $3$, also
forbidding $6$ leaves value zero, whereas forbidding $5$ leaves value three. Other checks cover
the legal follower set, a later block boundary, and a singleton at the smallest positive size.

Source: K. Suetsugu, Appendix A, Theorem A.2 (A. Siegel [19]) in U. Larsson and I. Saha,
[*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2),
arXiv:2405.20054v2 (11 August 2024), for the general values; the checks are proved here.
-/

namespace MathlibExtTest.GameTheory.AllButNim

open MetaMathlibExt.SpragueGrundy AllButNim

-- The exclusions apply to the amount removed, not to the successor heap size.
example : (game {3, 5} 8).moves 8 = {0, 1, 2, 4, 6, 7} := by decide

example : nimValue {3, 6} 6 = 0 ∧ nimValue {3, 5} 6 = 3 := by
  constructor <;> rw [nimValue_pair (by decide) (by decide)] <;> decide

-- Test the game semantics as well as the numerical formula: even after a complete block,
-- the residue class can contribute a nonzero offset.
example : Equiv (game {3, 6} 14) (nimHeap 5) := by
  have h := equiv_nimHeap_nimValue {3, 6} 14
  rwa [nimValue_pair (by decide) (by decide)] at h

example : nimValue {1} 0 = 0 ∧ nimValue {1} 1 = 0 ∧ nimValue {1} 2 = 1 := by
  norm_num [nimValue_singleton]

-- A large second exclusion does not create a late exception to the two-copy pattern.
example (n : ℕ) : nimValue {4, 101} (n + 8) = nimValue {4, 101} n + 4 :=
  nimValue_add_block (by decide : 0 < 4) (by decide : 4 ≤ 101) n

end MathlibExtTest.GameTheory.AllButNim
