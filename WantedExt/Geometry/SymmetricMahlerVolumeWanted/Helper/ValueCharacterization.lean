/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SymmetricMahlerVolumeWanted.Helper.CubeBounds

@[expose] public section

open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- The canonical Mahler inequality is equivalent to the catalogue's exact optimal base. -/
theorem conjecture_iff_mahlerVolumeProductConstant_eq_four :
    conjecture ↔ mahlerVolumeProductConstant = (4 : ℝ≥0∞) := by
  rw [conjecture_iff_four_le_mahlerVolumeProductConstant]
  exact ⟨fun h => le_antisymm mahlerVolumeProductConstant_le_four h, fun h => h.ge⟩

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
