/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnchoredHierarchyGap
import Mathlib.Tactic

/-! # Calibrated contrasts for noisy shared-membership readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5, Definition 3.21, p. 64. Vadhan tests joint hash evaluations on distinct inputs. The robust laminar cluster certificate with unknown label offsets is local. -/

namespace AnchoredHierarchyGapTest

-- A single cluster {0,1} weighs eight. At error one all four readings may err
-- against its contrast: a strict threshold of four need not detect weight eight.
private def bias : Fin 3 → ℤ := ![7,-11,20]
private def pair (w : ℤ) (i j : Fin 3) := bias i+bias j+if i≠2 ∧ j≠2 then w else 0
private def seen (w : ℤ) (i j : Fin 3) := pair w i j + if j=2 then 1 else -1
private def anchor (j : Fin 3) := bias j + if j=2 then -1 else 1
private def gap (w : ℤ) := (seen w 0 1-anchor 1)-(seen w 0 2-anchor 2)

example : gap 8=4 ∧ gap 9=5 ∧ seen 9 0 1<seen 9 0 2 := by
  decide

end AnchoredHierarchyGapTest
