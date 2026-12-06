/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedDavenportDivisibleProduct

/-! # Divisible products with unit and nonunit weights -/

open MetaMathlibExt

-- The weight 2 reduces the two coordinates to moduli 4 and 12.
example : weightedDavenport ({2} : Finset ℕ) (ZMod 8 × ZMod 24) = 15 := by
  exact weightedDavenport_zmod_prod_of_dvd 4 8 3 (by decide) (by decide) (by decide)
    {2} (by decide) (by decide) (by decide) (by decide)

-- For unit weight the formula agrees with the ordinary Davenport constant.
example : weightedDavenport ({1} : Finset ℕ) (ZMod 3 × ZMod 6) = 8 := by
  exact weightedDavenport_zmod_prod_of_dvd 3 3 2 (by decide) (by decide) (by decide)
    {1} (by decide) (by decide) (by decide) (by decide)
