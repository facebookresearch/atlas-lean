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

/-- Zero is feasible because only positive dimensions enter the lower bound. -/
@[simp] theorem zero_isAdmissibleMahlerBase : IsAdmissibleMahlerBase 0 := by
  intro n hn K _ _ _ _
  simp [zero_pow hn.ne']

/-- Every smaller nonnegative base inherits a universal Mahler lower bound. -/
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

/-- A base is feasible exactly when it does not exceed the optimal Mahler base. -/
theorem isAdmissibleMahlerBase_iff_le {c : ℝ≥0∞} :
    IsAdmissibleMahlerBase c ↔ c ≤ mahlerVolumeProductConstant := by
  constructor
  · intro hc
    exact le_sSup hc
  · intro hc
    exact isAdmissibleMahlerBase_mahlerVolumeProductConstant.of_le hc

/-- The canonical Mahler conjecture says that four is a feasible universal base. -/
theorem conjecture_iff_four_le_mahlerVolumeProductConstant :
    conjecture ↔ (4 : ℝ≥0∞) ≤ mahlerVolumeProductConstant := by
  change IsAdmissibleMahlerBase 4 ↔ (4 : ℝ≥0∞) ≤ mahlerVolumeProductConstant
  exact isAdmissibleMahlerBase_iff_le

/-- Factorial-normalized feasibility is equivalent to the source's divided bound. -/
theorem isAdmissibleMahlerBase_iff_divided {c : ℝ≥0∞} :
    IsAdmissibleMahlerBase c ↔
      ∀ (n : ℕ), 0 < n → ∀ K : Set (AmbientSpace n),
        Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
        MetaMathlibExt.IsOriginSymmetric K →
          c ^ n / (Nat.factorial n : ℝ≥0∞) ≤ volume K * volume (MetaMathlibExt.polarSet K) := by
  have hdiv (n : ℕ) (K : Set (AmbientSpace n)) :
      c ^ n / (Nat.factorial n : ℝ≥0∞) ≤ volume K * volume (MetaMathlibExt.polarSet K) ↔
        c ^ n ≤ (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K) := by
    have hzero : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    have htop : (Nat.factorial n : ℝ≥0∞) ≠ ∞ := by simp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      ENNReal.div_le_iff (x := c ^ n) (z := volume K * volume (MetaMathlibExt.polarSet K))
        hzero htop
  constructor
  · intro hc n hn K hconv hcompact hinterior hsymm
    exact (hdiv n K).mpr (hc n hn K hconv hcompact hinterior hsymm)
  · intro hc n hn K hconv hcompact hinterior hsymm
    exact (hdiv n K).mp (hc n hn K hconv hcompact hinterior hsymm)

/-- Full-dimensional symmetric convex bodies contain the origin in their interior. -/
theorem zero_mem_interior_of_nonempty {n : ℕ} {K : Set (AmbientSpace n)}
    (hconv : Convex ℝ K) (hsymm : MetaMathlibExt.IsOriginSymmetric K)
    (hne : (interior K).Nonempty) : (0 : AmbientSpace n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hne
  have hneg : -x ∈ K := (hsymm x).mp (interior_subset hx)
  have hmid := hconv.combo_self_interior_mem_interior hneg hx
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa using hmid

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
