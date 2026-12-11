/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GalledTreeChildEnumeration

/-! # Boundary cases for the component decomposition -/

open GalledTreeChild

-- Prescribing the reticulate labels is different from choosing them.
example : fixedLabelCount 3 2 = 6 ∧ oneComponentCount 3 2 = 18 := by decide

-- A component needs a free leaf; truncated factorial arguments must not count this case.
example : fixedLabelCount 3 3 = 0 ∧ fixedLabelCount 0 0 = 0 := by decide

-- The one-component terms do not already account for every network.
example : (List.range 3).map (oneComponentCount 3) = [3, 18, 18] ∧
    componentCount 3 = 48 := by decide +kernel

example : componentCount 0 = 0 := by decide

-- The constant term is omitted, and the binary branch contributes OTC(2)/2! = 3/2.
example : PowerSeries.coeff 1 branchSeries = 3 / 2 := by
  change ((∑ k ∈ Finset.range 2, (oneComponentCount 2 k : ℚ)) / 2) = 3 / 2
  decide +kernel
