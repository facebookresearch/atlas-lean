/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExplorerDirectorPath
meta import MathlibExt.GameTheory.ExplorerDirectorPath
import Mathlib.Tactic

/-!
**Two choices at the center, one schedule.**
On the seven-vertex path, starting at vertex three permits either endpoint on the first call.
Both reflected plays satisfy the same six distances. A singleton requires no call, and an
interior start on an eight-vertex path gives a rotated schedule.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §4, Theorem 4.4, pp. 9–10; these boundary and reflection checks are derived here.
-/

namespace MathlibExtTest.GameTheory.ExplorerDirectorPath

open MathlibExt.GameTheory.ExplorerDirectorPath

#guard requests 0 0 == []
#guard requests 1 1 == [1]
#guard requests 7 6 == [3, 4, 3, 4, 1, 4, 3]
#guard requests 6 3 == [3, 4, 3, 4, 3, 4]

private def leftFirst (i : ℕ) : Fin 7 := [3, 0, 4, 1, 5, 2, 6][i]?.getD 0
private def rightFirst (i : ℕ) : Fin 7 := [3, 6, 2, 5, 1, 4, 0][i]?.getD 0

example : LegalPrefix [3, 4, 3, 4, 3, 4] leftFirst 6 ∧
    LegalPrefix [3, 4, 3, 4, 3, 4] rightFirst 6 := by
  constructor <;> intro i hi <;> interval_cases i <;> simp [path_distance, leftFirst, rightFirst,
    Nat.dist]

example (x : Fin 1) : (requests 0 x).length = 0 := (nonadaptive_sweep 0 x).1

end MathlibExtTest.GameTheory.ExplorerDirectorPath
