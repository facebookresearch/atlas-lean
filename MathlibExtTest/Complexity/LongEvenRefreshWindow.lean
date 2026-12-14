/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LongEvenRefreshWindow
import Mathlib.Tactic

-- Advance agreement/disagreement ticket counts one tick at a time. Denominators
-- are brought to a common scale for a ten-tick period. A refresh starts in agreement.
private def gap (p L : ℕ) := ((List.range L).foldl (fun z _ =>
  (p*z.1+(4-p)*z.2.1,(4-p)*z.1+p*z.2.1,4*z.2.2+4*z.1)) (1,0,0)).2.2*4^(10-L)
private def readout (p x y z : ℕ) := gap p x+gap p y+gap p z
private def book (w W x y z : ℕ) := w*readout 3 x y z+(W-w)*readout 1 x y z

example : book 17 62 6 1 3>book 17 62 8 1 1 ∧ book 17 62 6 1 3>book 17 62 4 3 3 ∧
    book 17 62 6 1 3>book 17 62 2 4 4 := by decide
