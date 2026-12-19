/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedOutputCycleGarbling

namespace InformationTheory

open PairCycle

-- Six rows, a surcharge of one fifth, and uniform error one thirtieth.
example : IsLeast {r : ℝ | ∃ x y, fits 3 x y ∧ ∀ i < 3, ∀ b, err 3 (1/5) x y i b ≤ r}
    (1/30) := by
  convert (paired_output_cycle_garbling (n := 3) (d := 1/5) (by decide)
    (by norm_num) (by norm_num)).2 using 1; norm_num

end InformationTheory
