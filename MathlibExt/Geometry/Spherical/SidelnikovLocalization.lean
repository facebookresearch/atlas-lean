/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The rate formulas are adapted from `ComparatorChallenges/B_SphericalCodes.lean`,
OpenAI, `openai/ten-proofs`, revision `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`.
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
-/

module

public import MathlibExt.Geometry.Spherical.SphericalCodeHierarchy
import Mathlib.Tactic.Linarith

/-!
# Sidelnikov localization for spherical codes

Localization chooses a slice with parameter between zero and the outer cutoff, including both
endpoints. For `0 ≤ s < 1` and an objective bounded below on `[0,s]`, the costs add along nested
slices, so taking the best slice a second time gives the same envelope at `s`.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Ch. 2, §1.2, p. 30,
  eqs. (9)–(11), and §7.1–7.2, p. 61, eqs. (89)–(90).
  <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>
* V. M. Sidel'nikov, Math. USSR-Sb. **24** (1974), 147–157 (spherical slice inequality).
* G. A. Kabatianskii and V. I. Levenshtein, Problems Inform. Transmission **14** (1978), 1–17
  (slice inequality and Theorem 4 for the classical bound).
* OpenAI, `ComparatorChallenges/B_SphericalCodes.lean`, `SidelnikovLocalization` and
  `HigherHierarchy` (lines 28–36, 169–186 and 246–264).
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean>
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.SphericalCodeHierarchy

/-- **Cost of a spherical slice.** For real cutoffs `s, t` the cost in bits is
`sliceCost s t = (1/2) * log₂ ((1 - t) / (1 - s))`. The geometric range is `0 ≤ t ≤ s < 1`;
the definition uses total real division and logarithm at all inputs.

Source: Sidel'nikov (1974) and Kabatianskii–Levenshtein (1978), in the form used by OpenAI,
Ch. 2, (10) and (89). -/
def sliceCost (s t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.logb 2 ((1 - t) / (1 - s))

/-- **Sidelnikov localization.** For any `L : ℝ → ℝ` and `s : ℝ`, `localize L s` is the
real infimum of `L t + sliceCost s t` over `0 ≤ t ≤ s`, including both endpoints. The real
infimum of an empty or unbounded-below set is taken to be zero.

Source: OpenAI, Ch. 2, (89); the operator on arbitrary real objectives is the formulation of
`localizedEnvelope` in the cited spherical-code challenge. -/
def localize (L : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf ((fun t ↦ L t + sliceCost s t) '' Set.Icc 0 s)

/-- **Cost of the unchanged slice.** For every real `s`, `sliceCost s s = 0`, including `s = 1`.

Source: derived here using total real division and logarithm. -/
@[simp] lemma sliceCost_self (s : ℝ) : sliceCost s s = 0 := by
  by_cases h : 1 - s = 0 <;> simp [sliceCost, h]

/-- **Nonnegative slice cost.** If `t ≤ s < 1` are real, then `0 ≤ sliceCost s t`.

Source: derived here from monotonicity of the base-two logarithm. -/
lemma sliceCost_nonneg {s t : ℝ} (hts : t ≤ s) (hs : s < 1) : 0 ≤ sliceCost s t := by
  have h : 1 ≤ (1 - t) / (1 - s) := (one_le_div (sub_pos.mpr hs)).2 (by linarith)
  exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h)

/-- **Addition of slice costs.** If the three real cutoffs `s, t, u` are all strictly below
one, then `sliceCost s t + sliceCost t u = sliceCost s u`. No ordering of the cutoffs is needed.

Source: derived here from the logarithmic cost. -/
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

/-- **Upper bound from one slice.** Let `L : ℝ → ℝ`, `0 ≤ t ≤ s < 1`, and suppose some
real `m` satisfies `m ≤ L u` for every `u ∈ [0, s]`. Then `localize L s ≤ L t + sliceCost s t`.

Source: derived here from the defining infimum. -/
lemma localize_le_slice {L : ℝ → ℝ} {s t m : ℝ} (ht : t ∈ Set.Icc 0 s) (hs : s < 1)
    (hm : ∀ u ∈ Set.Icc 0 s, m ≤ L u) : localize L s ≤ L t + sliceCost s t :=
  csInf_le (costs_bddBelow hs hm) ⟨t, ht, rfl⟩

/-- **Lower bound for localization.** If `0 ≤ s < 1` and `m ≤ L t` for all `t ∈ [0, s]`,
where `L : ℝ → ℝ` and `m : ℝ`, then `m ≤ localize L s`.

Source: derived here from nonnegativity of the slice cost on this interval. -/
lemma le_localize {L : ℝ → ℝ} {s m : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) : m ≤ localize L s := by
  refine le_csInf ⟨_, s, ⟨hs₀, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hm t ht).trans (le_add_of_nonneg_right (sliceCost_nonneg ht.2 hs))

/-- **Right-endpoint bound.** If `0 ≤ s < 1` and there is a real lower bound for `L : ℝ → ℝ`
on `[0, s]`, then `localize L s ≤ L s`.

Source: derived here by taking the slice `t = s`. -/
lemma localize_le_self {L : ℝ → ℝ} {s m : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1)
    (hm : ∀ t ∈ Set.Icc 0 s, m ≤ L t) : localize L s ≤ L s := by
  simpa using localize_le_slice (t := s) ⟨hs₀, le_rfl⟩ hs hm

/-- **Localization at zero.** For any `L : ℝ → ℝ`, `localize L 0 = L 0`.

Source: derived here from the single admissible slice. -/
@[simp] lemma localize_zero (L : ℝ → ℝ) : localize L 0 = L 0 := by
  simp [localize]

/-- **Idempotence of localization.** If `0 ≤ s < 1` and some `m : ℝ` satisfies `m ≤ L t`
for every `t ∈ [0, s]`, then `localize (localize L) s = localize L s`. The objective
`L : ℝ → ℝ` need not be continuous or attain its infimum.

Source: derived here using addition of slice costs. -/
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

/-- **Spherical entropy in bits.** For `u : ℝ`, put
`h(u) = (1 + u) log₂(1 + u) - u log₂(u)`. The geometric argument is nonnegative; the total
real logarithm takes the value zero at zero and uses the absolute value at negative inputs.

Source: OpenAI, Ch. 2, §1.2, (9), on the geometric domain. -/
def sphericalEntropy (u : ℝ) : ℝ := (1 + u) * Real.logb 2 (1 + u) - u * Real.logb 2 u

/-- **Strict feasible costs for a single row.** For `t : ℝ`, this is the set of real
`z = sphericalEntropy a - sphericalEntropy b` for which there exist real `0 < b < a` with
`t < 2 * (a - b) * (1 + a + b) / ((1 + 2*a) * √(a * (1 + a)))`.

Source: OpenAI, Ch. 2, §1.2, (11), for the spectral and entropy objectives; the strict cutoff
follows the cited challenge file rather than the weak inequality in (90). -/
def rowObjectives (t : ℝ) : Set ℝ :=
  {z | ∃ a b : ℝ, 0 < b ∧ b < a ∧
    t < 2 * ((a - b) * (1 + a + b) / ((1 + 2 * a) * Real.sqrt (a * (1 + a)))) ∧
    z = sphericalEntropy a - sphericalEntropy b}

/-- **Nonnegative cost of a feasible row.** For real `t, z`, if `z ∈ rowObjectives t`,
then `0 ≤ z`. No additional bound on `t` is assumed.

Source: derived here from nonnegativity of the interlacing entropy objective. -/
lemma rowObjectives_nonneg {t z : ℝ} (hz : z ∈ rowObjectives t) : 0 ≤ z := by
  obtain ⟨a, b, hb, hba, _, rfl⟩ := hz
  have hi : Interlacing (![a, 0] : Fin 2 → ℝ) (![b] : Fin 1 → ℝ) := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    exact ⟨hba, hb⟩
  simpa [phi, Fin.sum_univ_two, sphericalEntropy] using hi.phi_nonneg

/-- **Existence of a feasible row.** For every real cutoff `t < 1`, `rowObjectives t`
contains at least one real cost.

Source: derived here by choosing `b = 1/2` and `a = 1 + 1/(1 - t)`. -/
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

/-- **Single-row rate.** For real `t`, `rowRate t = sInf (rowObjectives t)`. For `t < 1`,
this is the greatest lower bound of the entropy costs of strictly feasible rows. For `t ≥ 1`,
no row is feasible: its doubled spectral value is strictly less than one. The value is then
`0` by Lean's convention for the real infimum of the empty set.

Source: OpenAI, Ch. 2, §7.2, (90), with the strict cutoff of the cited challenge. The value
on the empty feasible set is a convention of the formalization. -/
def rowRate (t : ℝ) : ℝ := sInf (rowObjectives t)

/-- **Greatest lower bound of the row costs.** For any real `t < 1`, `rowRate t` is the
greatest lower bound of `rowObjectives t`.

Source: derived here from nonemptiness and nonnegativity of the feasible costs. -/
lemma isGLB_rowRate {t : ℝ} (ht : t < 1) : IsGLB (rowObjectives t) (rowRate t) :=
  isGLB_csInf (rowObjectives_nonempty ht) ⟨0, fun _ hz ↦ rowObjectives_nonneg hz⟩

/-- **Choices of localization objective.** The four cases are a fixed natural level
`level r`, the `hierarchy` over natural levels, the single `row`, and the `classical` objective.

Source: this indexing type is introduced here for the objectives in OpenAI, Ch. 2, (10),
(89) and (90). -/
inductive LocalizationObjective where
  /-- **Fixed level.** Selects the strict interlaced objective at level `r : ℕ` for localization.

  Source: OpenAI, Ch. 2, §7.1, (89). -/
  | level (r : ℕ)
  /-- **Hierarchy.** Selects the infimum over `r : ℕ` after each level has been localized.

  Source: OpenAI, Ch. 2, §7.1, (89). -/
  | hierarchy
  /-- **Single row.** Selects the two-coordinate row rate for localization.

  Source: OpenAI, Ch. 2, (11) and (90), with the strict cutoff of the cited challenge. -/
  | row
  /-- **Classical objective.** Selects spherical entropy at the classical threshold.

  Source: OpenAI, Ch. 2, §1.2, (10), following Kabatianskii–Levenshtein, Theorem 4. -/
  | classical

/-- **Localized spherical code rates.** For real `s`, write `T(L) = localize L s`. At
`level r` (`r : ℕ`), the value is `T(interlacedRate r)`; at `hierarchy` it is the real infimum
of these localized values over all `r : ℕ`. At `row` it is `T(rowRate)`. At `classical` it is
`T(t ↦ sphericalEntropy ((1/√(1 - t²) - 1)/2))`. The geometric range is `0 ≤ s < 1`.
Outside it the same formulas use Lean's total real square root, division, and logarithm:
for example, at `s = 1` the classical slice `t = 1` uses `1/√0 = 0`. These are definitions
of objectives, not bounds on code cardinalities.

Source: OpenAI, Ch. 2, §1.2, (9)–(11) and §7.1–7.2, (89)–(90), with strict feasibility as in
the cited challenge; the classical objective comes from Kabatianskii–Levenshtein, Theorem 4. -/
def localizedRate : LocalizationObjective → ℝ → ℝ
  | .level r, s => localize (interlacedRate (r : WithTop ℕ)) s
  | .hierarchy, s => sInf (Set.range fun r : ℕ ↦ localize (interlacedRate (r : WithTop ℕ)) s)
  | .row, s => localize rowRate s
  | .classical, s => localize (fun t ↦
      sphericalEntropy ((1 / Real.sqrt (1 - t ^ 2) - 1) / 2)) s

/-- **Comparison with a fixed level.** For each `r : ℕ` and real `0 ≤ s < 1`,
`localizedRate .hierarchy s ≤ localizedRate (.level r) s`.

Source: derived here from the hierarchy infimum in OpenAI, Ch. 2, §7.1, (89). -/
lemma localizedRate_hierarchy_le_level (r : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1) :
    localizedRate .hierarchy s ≤ localizedRate (.level r) s := by
  have h (j : ℕ) : 0 ≤ localizedRate (.level j) s :=
    le_localize hs₀ hs fun t ht ↦
      (isGLB_interlacedRate_of_nat j (ht.2.trans_lt hs)).2
        (zero_mem_lowerBounds_levelObjectives j t)
  exact csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact h j⟩ ⟨r, rfl⟩

end MathlibExt.Geometry.SphericalCodeHierarchy
