/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted
import MathlibExt.FieldTheory.EssentialDimensionSymmetricLowerBound

/-!
# Tests for the symmetric-group essential-dimension upper bound

The quintic and sextic bounds meet the lower bound. A septic descent uses at most four
parameters, exercising the upper bound beyond these exact cases.

Source: Buhler--Reichstein (1997), the classical Tschirnhaus bound
`ed_ℂ(Sₙ) ≤ n - 3` for `n ≥ 5`.
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry
namespace EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric
open MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

/-- The quintic bound is sharp. -/
theorem quintic_exact : edSn 5 = 2 := by
  have hu := buhlerReichstein1997UpperBound_wanted 5 (by decide)
  have hl := buhlerReichsteinDuncanLowerBound_wanted 5
  omega

/-- The sextic bound is sharp. -/
theorem sextic_exact : edSn 6 = 3 := by
  have hu := buhlerReichstein1997UpperBound_wanted 6 (by decide)
  have hl := buhlerReichsteinDuncanLowerBound_wanted 6
  omega

/-- The septic extension descends to a field with at most four parameters. -/
theorem septic_descent :
    ∃ F E : IntermediateField ℂ (rootsField 7), IsDescent 7 F E ∧ transDegNat F ≤ 4 := by
  let degrees := {d : ℕ | ∃ F E : IntermediateField ℂ (rootsField 7),
    IsDescent 7 F E ∧ transDegNat F ≤ d}
  have hne : degrees.Nonempty :=
    ⟨7, generalBaseField 7, ⊤, isDescent_generalBaseField 7,
      (transDegNat_generalBaseField 7).le⟩
  obtain ⟨F, E, hD, hd⟩ := Nat.sInf_mem hne
  have hu := buhlerReichstein1997UpperBound_wanted 7 (by decide)
  exact ⟨F, E, hD, hd.trans hu⟩

end EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted
end MathlibExtTest.AlgebraicGeometry
