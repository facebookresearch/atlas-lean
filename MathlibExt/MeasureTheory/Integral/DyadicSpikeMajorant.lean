/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Disjoint spikes with no integrable majorant

On disjoint supports, any common majorant bounds the pointwise sum as well. The dyadic
spikes below have masses tending to zero but not summable, so they cannot be dominated.
-/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-- **A finite-integral majorant for disjoint nonnegative functions.**
Suppose $F_n:X\to[0,\infty]$ are almost everywhere measurable on a measure space, and at
almost every point at most one $F_n$ is nonzero. There is an almost everywhere measurable
$G$ of finite integral with $F_n\le G$ almost everywhere for every $n$ if and only if
$\sum_n\int F_n\,d\mu$ is finite.

Source: derived here. The counterexample is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §7.5, Exercise 7.6, p. 64,
https://bass.math.uconn.edu/. The hint on p. 426 supplies disjoint dyadic spikes, not this
criterion. -/
theorem exists_finite_lintegral_majorant_iff_of_disjoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : ℕ → X → ℝ≥0∞} (hm : ∀ n, AEMeasurable (F n) μ)
    (hd : ∀ᵐ x ∂μ, ∀ i j, F i x ≠ 0 → F j x ≠ 0 → i = j) :
    (∃ G : X → ℝ≥0∞, AEMeasurable G μ ∧ (∫⁻ x, G x ∂μ) < ∞ ∧ ∀ n, F n ≤ᵐ[μ] G) ↔
      (∑' n, ∫⁻ x, F n x ∂μ) < ∞ := by
  rw [← lintegral_tsum hm]
  constructor
  · rintro ⟨G, _, hG, hb⟩
    refine (lintegral_mono_ae ?_).trans_lt hG
    filter_upwards [hd, ae_all_iff.mpr hb] with x hx hle
    by_cases he : ∃ i, F i x ≠ 0
    · obtain ⟨i, hi⟩ := he
      rw [tsum_eq_single i (fun j hj ↦ by_contra fun h ↦ hj (hx j i h hi))]
      exact hle i
    · push Not at he
      simp [he]
  · intro h
    exact ⟨_, AEMeasurable.tsum hm, h, fun n ↦ Eventually.of_forall fun x ↦ le_tsum (F · x) n⟩

local notation "geo" => (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
local notation "shell" => (fun n : ℕ ↦ Set.Ioo (geo (n + 2)) (geo (n + 1)))

/-- **Dyadic spikes with harmonic masses.**
For $k=n+1$ the spike is $2^k/k$ on $(2^{-k-1},2^{-k})$ and zero on the rest of the real line.

Source: the example is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §7.5, Exercise 7.6, p. 64, https://bass.math.uconn.edu/. The hint on
p. 426 gives these open intervals and heights. -/
@[expose] noncomputable def dyadicHarmonicSpike (n : ℕ) : ℝ → ℝ :=
  (shell n).indicator (fun _ ↦ 2 ^ (n + 1) / ((n : ℝ) + 1))

private lemma shell_unique {i j : ℕ} {x : ℝ} (hi : x ∈ shell i) (hj : x ∈ shell j) : i = j := by
  have ha : Antitone geo := (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).antitone
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (ha (show i + 2 ≤ j + 1 by omega))) (hi.1.trans hj.2))
  · exact h
  · exact False.elim ((not_lt_of_ge (ha (show j + 2 ≤ i + 1 by omega))) (hj.1.trans hi.2))

private lemma spike_mass (n : ℕ) :
    (∫ x, dyadicHarmonicSpike n x) = (1 / 2) * (1 / ((n : ℝ) + 1)) := by
  have hle : geo (n + 2) ≤ geo (n + 1) :=
    (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).antitone (by omega)
  rw [dyadicHarmonicSpike, integral_indicator_const _ measurableSet_Ioo,
    Real.volume_real_Ioo_of_le hle, smul_eq_mul]
  simp only [one_div, inv_pow, pow_succ]
  field_simp
  ring

/-- **The dyadic spikes and their integrals vanish, but they have no integrable majorant.**
The spikes are nonnegative integrable real functions on the Lebesgue line. At every point their
values tend to zero, and their integrals tend to zero. Nevertheless no integrable real $G$
dominates each spike almost everywhere; in particular none does so at every point.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §7.5, Exercise 7.6, p. 64, https://bass.math.uconn.edu/. The hint on p. 426
gives the intervals and heights. Excluding even almost-everywhere domination is derived here. -/
theorem dyadicHarmonicSpike_no_majorant :
    (∀ n x, 0 ≤ dyadicHarmonicSpike n x) ∧ (∀ n, Integrable (dyadicHarmonicSpike n)) ∧
      (∀ x, Tendsto (fun n ↦ dyadicHarmonicSpike n x) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∫ x, dyadicHarmonicSpike n x) atTop (𝓝 0) ∧
      ¬∃ G : ℝ → ℝ, Integrable G ∧ ∀ n, dyadicHarmonicSpike n ≤ᵐ[volume] G := by
  have hn (n : ℕ) (x : ℝ) : 0 ≤ dyadicHarmonicSpike n x :=
    indicator_nonneg (fun _ _ ↦ by positivity) x
  have hi (n : ℕ) : Integrable (dyadicHarmonicSpike n) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  refine ⟨hn, hi, ?_, ?_, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    by_cases he : ∃ i, x ∈ shell i
    · obtain ⟨i, hi⟩ := he
      filter_upwards [eventually_gt_atTop i] with j hj
      exact (indicator_of_notMem (fun hx ↦ hj.ne' (shell_unique hx hi)) _).symm
    · push Not at he
      exact Eventually.of_forall fun n ↦ (indicator_of_notMem (he n) _).symm
  · simpa only [spike_mass, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  · rintro ⟨G, hG, hb⟩
    let F (n : ℕ) (x : ℝ) := ENNReal.ofReal (dyadicHarmonicSpike n x)
    have hm (n : ℕ) : AEMeasurable (F n) volume := (hi n).1.aemeasurable.ennreal_ofReal
    have hd : ∀ᵐ x ∂volume, ∀ i j, F i x ≠ 0 → F j x ≠ 0 → i = j := by
      apply Eventually.of_forall
      intro x i j h₁ h₂
      apply shell_unique (x := x) <;> by_contra hx
      · exact h₁ (by
          simp only [F, dyadicHarmonicSpike, indicator_of_notMem hx, ENNReal.ofReal_zero])
      · exact h₂ (by
          simp only [F, dyadicHarmonicSpike, indicator_of_notMem hx, ENNReal.ofReal_zero])
    have hfin : (∑' n, ∫⁻ x, F n x) < ∞ :=
      (exists_finite_lintegral_majorant_iff_of_disjoint hm hd).mp
      ⟨_, hG.1.aemeasurable.ennreal_ofReal, (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hG.2,
        fun n ↦ (hb n).mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx⟩
    have he (n : ℕ) : (∫⁻ x, F n x) = ENNReal.ofReal (∫ x, dyadicHarmonicSpike n x) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))).symm
    simp_rw [he, spike_mass] at hfin
    let u (n : ℕ) := ((1 / 2) * (1 / ((n : ℝ) + 1))).toNNReal
    have hu : Summable (fun n ↦ (u n : ℝ)) := by
      apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
      simpa only [u, ENNReal.ofReal] using hfin.ne
    have hh := hu.mul_left 2
    have hh' : Summable (fun n : ℕ ↦ 1 / (↑(n + 1) : ℝ)) := by
      convert hh using 1
      funext n
      change 1 / (↑(n + 1) : ℝ) = 2 * (((1 / 2) * (1 / ((n : ℝ) + 1))).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by positivity), Nat.cast_add, Nat.cast_one]
      ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hh')

end MeasureTheory
