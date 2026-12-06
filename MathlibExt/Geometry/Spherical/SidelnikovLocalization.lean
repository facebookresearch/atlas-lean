/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The rate formulas are adapted from `ComparatorChallenges/B_SphericalCodes.lean`,
OpenAI, `openai/ten-proofs`, revision `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`.
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0.
-/

module

public import MathlibExt.Geometry.Spherical.SphericalCodeHierarchy
import Mathlib.Tactic.Linarith

/-!
# Sidelnikov localization for spherical codes

Localization chooses a slice with parameter between zero and the outer cutoff, including both
endpoints. For `0 ≤ s < 1` and an objective bounded below on `[0,s]`, the costs add along nested
slices, so taking the best slice a second time gives the same envelope at `s`.

## Reference

* OpenAI, `ComparatorChallenges/B_SphericalCodes.lean`, `SidelnikovLocalization` and
  `HigherHierarchy` (lines 28–36, 169–186 and 246–264).
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean>
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.SphericalCodeHierarchy

/-- Cost of passing from an outer spherical-code cutoff `s` to the inner cutoff `t`, in bits.
The geometric range is `0 ≤ t ≤ s < 1`. -/
def sliceCost (s t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.logb 2 ((1 - t) / (1 - s))

/-- The Sidelnikov localization of an objective is its infimum after charging for the slice.
Both endpoints are available. This is a real infimum, hence zero on an empty or unbounded-below
set. The geometric range of the outer cutoff is `0 ≤ s < 1`. -/
def localize (L : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf ((fun t ↦ L t + sliceCost s t) '' Set.Icc 0 s)

@[simp] lemma sliceCost_self {s : ℝ} (hs : s < 1) : sliceCost s s = 0 := by
  simp [sliceCost, (sub_pos.mpr hs).ne']

lemma sliceCost_nonneg {s t : ℝ} (hts : t ≤ s) (hs : s < 1) : 0 ≤ sliceCost s t := by
  have h : 1 ≤ (1 - t) / (1 - s) := (one_le_div (sub_pos.mpr hs)).2 (by linarith)
  exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h)

/-- Costs add along nested slices. -/
lemma sliceCost_add {s t u : ℝ} (hs : s < 1) (ht : t < 1) (hu : u < 1) :
    sliceCost s t + sliceCost t u = sliceCost s u := by
  simp only [sliceCost, Real.logb_div (sub_pos.mpr ht).ne' (sub_pos.mpr hs).ne',
    Real.logb_div (sub_pos.mpr hu).ne' (sub_pos.mpr ht).ne',
    Real.logb_div (sub_pos.mpr hu).ne' (sub_pos.mpr hs).ne']
  ring

private lemma costs_bddBelow {L : ℝ → ℝ} {s m : ℝ} (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) :
    BddBelow ((fun t ↦ L t + sliceCost s t) '' Set.Icc 0 s) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (hm t ht).trans (le_add_of_nonneg_right (sliceCost_nonneg ht.2 hs))

/-- Every admissible slice gives an upper bound for the localized objective. -/
lemma localize_le_slice {L : ℝ → ℝ} {s t m : ℝ} (ht : t ∈ Set.Icc 0 s) (hs : s < 1)
    (hm : ∀ u ∈ Set.Icc 0 s, m ≤ L u) : localize L s ≤ L t + sliceCost s t :=
  csInf_le (costs_bddBelow hs hm) ⟨t, ht, rfl⟩

/-- A uniform lower bound for the unlocalized objective survives localization. -/
lemma le_localize {L : ℝ → ℝ} {s m : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) : m ≤ localize L s := by
  refine le_csInf ⟨_, s, ⟨hs₀, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hm t ht).trans (le_add_of_nonneg_right (sliceCost_nonneg ht.2 hs))

/-- At the right endpoint one pays no cost, so localization cannot increase a rate. -/
lemma localize_le_self {L : ℝ → ℝ} {s m : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) : localize L s ≤ L s := by
  simpa [sliceCost_self hs] using localize_le_slice (t := s) ⟨hs₀, le_rfl⟩ hs hm

@[simp] lemma localize_zero (L : ℝ → ℝ) : localize L 0 = L 0 := by
  simp [localize, sliceCost]

/-- For `0 ≤ s < 1` and `L` bounded below on `[0,s]`, localizing twice gives the same value at
`s` as localizing once: nested slices have the cost of the direct slice. Neither continuity nor
attainment of the infimum is needed. -/
lemma localize_idempotent {L : ℝ → ℝ} {s m : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) : localize (localize L) s = localize L s := by
  have hrest {t : ℝ} (ht : t ∈ Set.Icc 0 s) : ∀ u ∈ Set.Icc 0 t, m ≤ L u :=
    fun u hu ↦ hm u ⟨hu.1, hu.2.trans ht.2⟩
  apply le_antisymm (localize_le_self hs₀ hs fun t ht ↦
    le_localize ht.1 (ht.2.trans_lt hs) (hrest ht))
  refine le_csInf ⟨_, s, ⟨hs₀, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  apply sub_le_iff_le_add.mp
  change localize L s - sliceCost s t ≤ sInf ((fun u ↦ L u + sliceCost t u) '' Set.Icc 0 t)
  refine le_csInf ⟨_, t, ⟨ht.1, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu' : u ∈ Set.Icc 0 s := ⟨hu.1, hu.2.trans ht.2⟩
  have h := localize_le_slice hu' hs hm
  rw [← sliceCost_add hs (ht.2.trans_lt hs) (hu'.2.trans_lt hs)] at h
  linarith

/-- Spherical entropy in bits, with entropy zero at `u = 0` by continuity. -/
def sphericalEntropy (u : ℝ) : ℝ := (1 + u) * Real.logb 2 (1 + u) - u * Real.logb 2 u

/-- The single-row variational feasible values. Its two coordinates satisfy `0 < b < a`, and
its spectral cutoff is strict. This is not the level-zero interlacing, which has no inner
coordinate. -/
def rowObjectives (t : ℝ) : Set ℝ :=
  {z | ∃ a b : ℝ, 0 < b ∧ b < a ∧
    t < 2 * ((a - b) * (1 + a + b) / ((1 + 2 * a) * Real.sqrt (a * (1 + a)))) ∧
    z = sphericalEntropy a - sphericalEntropy b}

/-- Every admissible row has nonnegative entropy cost. Adjoin zero as a second outer entry
to obtain exactly this entropy difference in the interlacing hierarchy. -/
lemma rowObjectives_nonneg {t z : ℝ} (hz : z ∈ rowObjectives t) : 0 ≤ z := by
  obtain ⟨a, b, hb, hba, _, rfl⟩ := hz
  have hi : Interlacing (![a, 0] : Fin 2 → ℝ) (![b] : Fin 1 → ℝ) := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    exact ⟨hba, hb⟩
  simpa [phi, Fin.sum_univ_two, sphericalEntropy] using hi.phi_nonneg

/-- Positive inner coordinates do not make the row feasible set empty at zero or at cutoffs
approaching one. Fix `b = 1/2` and take an outer coordinate growing like `1/(1-t)`. -/
lemma rowObjectives_nonempty {t : ℝ} (ht : t < 1) : (rowObjectives t).Nonempty := by
  let a : ℝ := 1 + 1 / (1 - t)
  have h : 0 < 1 - t := sub_pos.mpr ht
  have ha : 1 < a := by
    dsimp [a]
    linarith [one_div_pos.mpr h]
  have hroot : 0 < Real.sqrt (a * (1 + a)) := Real.sqrt_pos.2 (by positivity)
  have hbound : Real.sqrt (a * (1 + a)) ≤ a + 1 / 2 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  refine ⟨_, a, 1 / 2, by norm_num, by linarith, ?_, rfl⟩
  have hd : 0 < (1 + 2 * a) * Real.sqrt (a * (1 + a)) := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hd]
  by_cases ht₀ : t < 0
  · have hab : 0 < a - 1 / 2 := by linarith
    exact (mul_neg_of_neg_of_pos ht₀ hd).trans (by positivity)
  have hid : a * (1 - t) = (1 - t) + 1 := by dsimp [a]; field_simp
  have hprod : 1 < (1 - t) * (a + 1 / 2) := by linarith
  have hbig : 1 < (1 - t) * (a + 1 / 2) * (a + 1 / 2) :=
    one_lt_mul hprod.le (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 ≤ t * (1 + 2 * a) by
    exact mul_nonneg (le_of_not_gt ht₀) (by positivity))
  nlinarith only [hmul, hbig]

/-- The infimum of the feasible single-row entropy differences. -/
def rowRate (t : ℝ) : ℝ := sInf (rowObjectives t)

/-- The row rate is the greatest lower bound of a nonempty set for every cutoff below one. -/
lemma isGLB_rowRate {t : ℝ} (ht : t < 1) : IsGLB (rowObjectives t) (rowRate t) :=
  isGLB_csInf (rowObjectives_nonempty ht) ⟨0, fun _ hz ↦ rowObjectives_nonneg hz⟩

/-- Four choices of objective for the Sidelnikov localization. A hierarchy chooses the level
*after* localizing each fixed level; `row` and `classical` use different unlocalized functions. -/
inductive LocalizationObjective where
  | level (r : ℕ)
  | hierarchy
  | row
  | classical

/-- **Localized spherical code rates.** For a natural level, localize the strict interlaced
objective; for the hierarchy, take the infimum of those localized rates over all levels. For a
single row, localize the two-coordinate `rowRate`. For the classical rate, localize spherical
entropy evaluated at `(1 / √(1 - t²) - 1) / 2`. These are variational quantities, not assertions
about the asymptotic growth of spherical codes. -/
def localizedRate : LocalizationObjective → ℝ → ℝ
  | .level r, s => localize (interlacedRate (r : WithTop ℕ)) s
  | .hierarchy, s => sInf (Set.range fun r : ℕ ↦ localize (interlacedRate (r : WithTop ℕ)) s)
  | .row, s => localize rowRate s
  | .classical, s => localize (fun t ↦
      sphericalEntropy ((1 / Real.sqrt (1 - t ^ 2) - 1) / 2)) s

/-- The localized hierarchy is bounded above by every localized level on the geometric range. -/
lemma localizedHierarchy_le_level (r : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1) :
    localizedRate .hierarchy s ≤ localizedRate (.level r) s := by
  have h (j : ℕ) : 0 ≤ localizedRate (.level j) s :=
    le_localize hs₀ hs fun t ht ↦
      (isGLB_interlacedRate_of_nat j (ht.2.trans_lt hs)).2
        (zero_mem_lowerBounds_levelObjectives j t)
  exact csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact h j⟩ ⟨r, rfl⟩

end MathlibExt.Geometry.SphericalCodeHierarchy
