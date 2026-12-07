/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDensityFourPeriodicApproximationWanted

/-!
# Tests for periodic approximation of the four-dimensional packing density

Uses `periodicApproximation_wanted` at the concrete errors `1 / 100` and `1 / 2`, compares the
periodic packing it yields with an arbitrary packing, and derives, using it at every positive
error, that a bound on the upper densities of all periodic packings bounds the sphere-packing
density of `ℝ⁴`, which is therefore the supremum of the upper densities of periodic packings.
-/

namespace MathlibExtTest.Geometry.SpherePackingDensityFourPeriodicApproximationWanted

open MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- With the error `1 / 100` there is a periodic packing within `1 / 100` of `Δ₄`. -/
example : ∃ P : Packing,
    P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal (1 / 100) :=
  periodicApproximation_wanted _ (by norm_num)

/-- A periodic packing within `1 / 2` of `Δ₄` is within `1 / 2` of every packing. -/
example : ∃ P : Packing, P.IsPeriodic ∧
    ∀ Q : Packing, upperDensity Q ≤ upperDensity P + ENNReal.ofReal (1 / 2) := by
  obtain ⟨P, hP, hle⟩ := periodicApproximation_wanted (1 / 2) (by norm_num)
  exact ⟨P, hP, fun Q => (le_iSup upperDensity Q).trans hle⟩

/-- If every periodic packing has upper density at most `c`, then so does `Δ₄`: periodic packings
come within every positive error of `Δ₄`. -/
example (c : ENNReal) (h : ∀ P : Packing, P.IsPeriodic → upperDensity P ≤ c) :
    spherePackingDensity4 ≤ c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_wanted ε (by exact_mod_cast hε)
  rw [ENNReal.ofReal_coe_nnreal] at hle
  exact hle.trans (by gcongr; exact h P hP)

/-- The sphere-packing density of `ℝ⁴` is the supremum of the upper densities of the periodic
packings. -/
example : spherePackingDensity4 = ⨆ (P : Packing) (_ : P.IsPeriodic), upperDensity P := by
  refine le_antisymm ?_ (iSup₂_le fun P _ => le_iSup upperDensity P)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_wanted ε (by exact_mod_cast hε)
  rw [ENNReal.ofReal_coe_nnreal] at hle
  exact hle.trans (by gcongr; exact le_iSup₂_of_le P hP le_rfl)

end MathlibExtTest.Geometry.SpherePackingDensityFourPeriodicApproximationWanted
