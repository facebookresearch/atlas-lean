/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RectangularCheckCompletionSpace
import Mathlib.Tactic

/-! # Rectangular erasures under additive parity checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problems 5.4–5.5, pp. 160–162. Vadhan describes linear codes and bipartite parity checks. The rectangular residual-sum model and full completion count are proved here. -/

open MathlibExt.InformationTheory.RectangularCheckCompletionSpace
namespace RectangularCheckCompletionSpaceTest
-- In a two-by-two integer patch with zero margins, the free entry fixes all three others.
private def grid := fill (fun _ : Option Unit ↦ (0:ℤ)) (fun _ : Option Unit ↦ 0) (fun _ _ ↦ 3)
example : grid none none=3 ∧ grid (some ()) none= -3 := by norm_num [grid,fill]
end RectangularCheckCompletionSpaceTest
