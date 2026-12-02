/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SymmetricMahlerVolumeWanted

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- Nonnegative bases of universal factorial-normalized Mahler lower bounds. -/
def IsAdmissibleMahlerBase (c : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        c ^ n ≤ (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K)

/-- The supremum of dimension-independent nonnegative Mahler bases. -/
noncomputable def mahlerVolumeProductConstant : ℝ≥0∞ :=
  sSup {c | IsAdmissibleMahlerBase c}

theorem IsAdmissibleMahlerBase.of_le {a b : ℝ≥0∞}
    (hb : IsAdmissibleMahlerBase b) (hab : a ≤ b) : IsAdmissibleMahlerBase a := by
  intro n hn K hconv hcompact hinterior hsymm
  exact (pow_le_pow_left₀ (show 0 ≤ a from zero_le) hab n).trans
    (hb n hn K hconv hcompact hinterior hsymm)

/-- The supremum itself satisfies every universal Mahler lower bound. -/
theorem isAdmissibleMahlerBase_mahlerVolumeProductConstant :
    IsAdmissibleMahlerBase mahlerVolumeProductConstant := by
  intro n hn K hconv hcompact hinterior hsymm
  change (sSup {c | IsAdmissibleMahlerBase c}) ^ n ≤
    (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K)
  rw [sSup_eq_iSup, ENNReal.iSup₂_pow_of_ne_zero _ hn.ne']
  exact iSup_le fun c => iSup_le fun hc =>
    hc n hn K hconv hcompact hinterior hsymm

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
