/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricEdSnSixWanted

/-!
# A three-parameter descent for the general sextic

The essential dimension theorem implies that a descent attaining transcendence degree
exactly three exists.

Source: Buhler--Reichstein (1997), exact value `ed_ℂ(S₆) = 3`.
-/

namespace MathlibExtTest.AlgebraicGeometry.EssentialDimensionSymmetricEdSnSixWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric
open MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

example : ∃ F E : IntermediateField ℂ (rootsField 6), IsDescent 6 F E ∧ transDegNat F = 3 := by
  let degrees := {d : ℕ | ∃ F E : IntermediateField ℂ (rootsField 6),
    IsDescent 6 F E ∧ transDegNat F ≤ d}
  have hmin : sInf degrees = 3 := edSn_six_wanted
  have hne : degrees.Nonempty :=
    ⟨6, generalBaseField 6, ⊤, isDescent_generalBaseField 6, (transDegNat_generalBaseField 6).le⟩
  obtain ⟨F, E, hD, hle⟩ := Nat.sInf_mem hne
  have hge : sInf degrees ≤ transDegNat F := Nat.sInf_le ⟨F, E, hD, le_rfl⟩
  exact ⟨F, E, hD, (le_antisymm hle hge).trans hmin⟩

end MathlibExtTest.AlgebraicGeometry.EssentialDimensionSymmetricEdSnSixWanted
