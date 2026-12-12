/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FDCommonConsequences

/-! # Common consequences of distinct dependency chains -/

namespace Cslib.Databases.FDCommonConsequencesTests

private def leftFDs : Finset (FD (Fin 4)) := {⟨{0}, {1}⟩, ⟨{1}, {3}⟩}
private def rightFDs : Finset (FD (Fin 4)) := {⟨{0}, {2}⟩, ⟨{2}, {3}⟩}

-- Each theory closes {0,3} differently, but their closed sets can intersect in exactly {0,3}.
example : attrClosure (FD.commonConsequences leftFDs rightFDs) {0, 3} = {0, 3} :=
  (attrClosure_commonConsequences_eq_self_iff leftFDs rightFDs {0, 3}).mpr
    ⟨{0, 1, 3}, {0, 2, 3}, by decide, by decide, by decide⟩

-- The premise sets are disjoint, yet each entails 0 → 3, so {0} is not closed for their meet.
example : attrClosure (FD.commonConsequences leftFDs rightFDs) {0} ≠ {0} := by
  intro h
  obtain ⟨Y, Z, hY, hZ, htrace⟩ :=
    (attrClosure_commonConsequences_eq_self_iff leftFDs rightFDs {0}).mp h
  have h0 : (0 : Fin 4) ∈ Y ∩ Z := by
    rw [htrace]
    exact Finset.mem_singleton_self _
  have hleft : Derives leftFDs ⟨{0}, {3}⟩ :=
    Derives.trans (Y := {1}) (Derives.mem (by decide)) (Derives.mem (by decide))
  have hright : Derives rightFDs ⟨{0}, {3}⟩ :=
    Derives.trans (Y := {2}) (Derives.mem (by decide)) (Derives.mem (by decide))
  have hy : Derives leftFDs ⟨Y, {3}⟩ :=
    Derives.trans (Derives.refl (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp h0).1)) hleft
  have hz : Derives rightFDs ⟨Z, {3}⟩ :=
    Derives.trans (Derives.refl (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp h0).2)) hright
  have hy3 := derives_iff_subset_attrClosure.mp hy (Finset.mem_singleton_self (3 : Fin 4))
  have hz3 := derives_iff_subset_attrClosure.mp hz (Finset.mem_singleton_self (3 : Fin 4))
  rw [hY] at hy3
  rw [hZ] at hz3
  have h3 : (3 : Fin 4) ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hy3, hz3⟩
  rw [htrace] at h3
  exact (by decide : (3 : Fin 4) ∉ ({0} : Finset (Fin 4))) h3

end Cslib.Databases.FDCommonConsequencesTests
