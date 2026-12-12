/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WalkDoublingInformation

open InformationTheory.WalkDoubling Finset

-- Two and four steps: the earlier endpoint can already equal zero. Its count can be 0, 1, 2.
example : let m := fun i : Fin 3 => ((2 : ℕ).choose i.val : ℝ)/4
    let J := fun t : Fin 3 × Fin 5 => m t.1 * ∑ j, if t.1.val+j.val=t.2.val then m j else 0
    (9/128 : ℝ) ≤ ∑ t, J t * Real.log (J t / (m t.1 * ∑ i, J (i,t.2))) := by
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using walk_doubling_information 2 (by decide)
