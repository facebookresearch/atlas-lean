/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalSetStrictGrowth

/-! # Checks for strict growth of the coalescence image -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalSetStrictGrowth

open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

set_option linter.privateModule false

noncomputable section

-- At five lineages the two-epoch image sits strictly inside the three-epoch image.
example : coalSet 5 2 ⊂ coalSet 5 3 :=
  coalSet_strict_growth (by decide) (by decide) (by decide)

-- Hence every two-epoch vector is attained with three epochs ...
example : coalSet 5 2 ⊆ coalSet 5 3 :=
  (Set.ssubset_iff_subset_ne.mp (coalSet_strict_growth (by decide) (by decide) (by decide))).1

-- ... but some three-epoch vector is not attained with two.
example : ∃ c, c ∈ coalSet 5 3 ∧ c ∉ coalSet 5 2 := by
  have h := coalSet_strict_growth (n := 5) (k := 2) (by decide) (by decide) (by decide)
  have hsub := (Set.ssubset_iff_subset_ne.mp h).1
  have hne := (Set.ssubset_iff_subset_ne.mp h).2
  by_contra hcon
  apply hne
  apply Set.Subset.antisymm hsub
  intro c hc
  by_contra hnc
  exact hcon ⟨c, hc, hnc⟩

end

end DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalSetStrictGrowth
