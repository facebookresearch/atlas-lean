/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.GridNormDensity

open Cslib.Complexity.GridRegularity Cslib.GridNormWanted

-- Rows and columns may repeat even when there are fewer of them than the grid dimensions.
example (B : Unit → Bool → Bool) :
    density B ≤ gridNorm (fun x y => if B x y then 1 else 0) 3 4 :=
  grid_norm_ge_density B 3 4 (by decide) (by decide)
