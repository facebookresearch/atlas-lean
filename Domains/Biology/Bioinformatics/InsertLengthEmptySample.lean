/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.InsertLengthIndelDetection

/-!
# Insert-length confidence intervals with no spanning insert

The Gaussian sample-mean law requires a positive sample size. Substituting zero in the
error-function expressions gives `1 / 2` or `0`, but does not compute the probability of
an interval event for an empty sample. Here `meanLength` uses Lean's convention `0 / 0 = 0`.
Its conditional law on a positive-mass zero-count event is therefore a point mass. We separate
that atom from the positive-count part of each of the three Poisson mixtures.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Domains.Biology.ComputationalBiology.InsertLengthIndelDetection

namespace Domains.Biology.Bioinformatics.InsertLength

/-- On a zero-count event of nonzero mass under a finite measure, the conditional law of the
mean insert length is the point mass at zero. This uses the definition of `meanLength` on an
empty sample, not a Gaussian sampling law.

Sources: Wendl and Wilson, *Statistical aspects of discerning indel-type structural variation
via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eqs. (2)–(3), and Methods,
Proof of Theorem 1 (positive sample size). The empty-sample statement is derived here. -/
theorem hasLaw_meanLength_zeroSpanners {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : Ω → ℕ} (hK : Measurable K) (L : ℕ → Ω → ℝ)
    (h0 : P (K ⁻¹' {0}) ≠ 0) :
    HasLaw (meanLength K L) (Measure.dirac 0) P[|K ⁻¹' {0}] := by
  letI := cond_isProbabilityMeasure h0
  have hc : HasLaw (fun _ : Ω => (0 : ℝ)) (Measure.dirac 0) P[|K ⁻¹' {0}] :=
    ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩
  apply hc.congr
  apply ae_cond_of_forall_mem (hK (measurableSet_singleton 0))
  intro ω hω
  change K ω = 0 at hω
  simp [meanLength, hω]

/-- The conditional probability of the literal one-sided event `meanLength ≤ b` given no
spanning inserts is never one half, for any real cutoff `b` and any positive-mass zero-count
event under a finite measure. It is one if `0 ≤ b`, and zero otherwise.

Sources: Wendl and Wilson (2009), Theorem 1, Eq. (3), and Theorem 4, Eq. (8). This refutation of
interpreting the zero-index value of Eq. (3) as a literal interval probability is derived here. -/
theorem zeroSpanners_oneTailed_ne_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : Ω → ℕ} (hK : Measurable K) (L : ℕ → Ω → ℝ)
    (h0 : P (K ⁻¹' {0}) ≠ 0) (b : ℝ) :
    (P[|K ⁻¹' {0}]).real {ω | meanLength K L ω ≤ b} ≠ 1 / 2 := by
  rw [(hasLaw_meanLength_zeroSpanners hK L h0).measureReal_eq (p := fun x => x ≤ b)
    measurableSet_Iic]
  by_cases hb : 0 ≤ b <;> norm_num [measureReal_def, Measure.dirac_apply, indicator, hb]

private theorem poisson_interval_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ} {r : ℝ≥0}
    (h : IsNullModel P K L μ s) (hr : HasLaw K (poissonMeasure r) P) {B : Set ℝ}
    (hB : MeasurableSet B) {f : ℕ → ℝ}
    (hf : ∀ k, 0 < k → P (K ⁻¹' {k}) ≠ 0 →
      (P[|K ⁻¹' {k}]).real (meanLength K L ⁻¹' B) = f k) :
    P.real (meanLength K L ⁻¹' B) = (poissonMeasure r).real {0} * (Measure.dirac 0).real B +
      ∑' n : ℕ, (poissonMeasure r).real {n + 1} * f (n + 1) := by
  let w := fun k : ℕ => (poissonMeasure r).real {k}
  let q := fun k : ℕ => (P[|K ⁻¹' {k}]).real (meanLength K L ⁻¹' B)
  have hm : Measurable (meanLength K L) := by
    have hL := h.measurable_L
    have hg : Measurable fun p : ℕ × Ω => (∑ i ∈ Finset.range p.1, L i p.2) / (p.1 : ℝ) :=
      measurable_from_prod_countable_right fun n => by dsimp; fun_prop
    exact hg.comp (h.measurable_K.prodMk measurable_id)
  have hw : Summable w := by simpa only [w, poissonMeasure_real_singleton] using
      (hasSum_one_poissonMeasure r).summable
  have hsum : Summable fun k => w k * q k := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hw
  have replaceTerm (k : ℕ) (t : ℝ) (ht : P (K ⁻¹' {k}) ≠ 0 → q k = t) :
      w k * q k = w k * t := by
    by_cases hk : P (K ⁻¹' {k}) = 0
    · have he : P (K ⁻¹' {k}) = poissonMeasure r {k} :=
        hr.measure_eq (p := fun x => x ∈ ({k} : Set ℕ)) (measurableSet_singleton k)
      simp [w, measureReal_def, ← he, hk]
    · rw [ht hk]
  rw [measureReal_eq_tsum_poisson hr h.measurable_K (hm hB) (c := q) (fun _ _ => rfl),
    hsum.tsum_eq_zero_add]
  refine congrArg₂ (· + ·) (replaceTerm 0 _ fun h0 => ?_) (tsum_congr fun n => ?_)
  · exact (hasLaw_meanLength_zeroSpanners h.measurable_K L h0).measureReal_eq
      (p := fun x => x ∈ B) hB
  · exact replaceTerm (n + 1) _ (hf (n + 1) n.succ_pos)

/-- Under the Gaussian null model with positive standard deviation and Poisson count of rate
`r`, the probability that the mean length is at most `μ + δ` is the standard one-tailed
confidence probability plus `P(K = 0) · (𝟙{0 ≤ μ + δ} − 1/2)`. The mean of no inserts is zero.

Sources: Wendl and Wilson (2009), Theorem 1, Eq. (3), Theorem 4, Eq. (8), and Corollary 5
(deletion interval). The correction for a deterministic empty-sample value is derived here. -/
theorem prob_meanLength_le_corrected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ} {r : ℝ≥0}
    (h : IsNullModel P K L μ s) (hs : 0 < s) (δ : ℝ) (hr : HasLaw K (poissonMeasure r) P) :
    P.real {ω | meanLength K L ω ≤ μ + δ} = confidenceProbOneTailed r s δ +
      (poissonMeasure r).real {0} * ((if 0 ≤ μ + δ then 1 else 0) - 1 / 2) := by
  have e := poisson_interval_split h hr (B := Iic (μ + δ)) measurableSet_Iic
    (f := samplingProbOneTailed s δ) fun _ hk hk' => cond_real_meanLength_le h hs hk hk' δ
  rw [show {ω | meanLength K L ω ≤ μ + δ} = meanLength K L ⁻¹' Iic (μ + δ) from rfl, e,
    confidenceProbOneTailed_eq_add]
  by_cases hb : 0 ≤ μ + δ <;> simp [measureReal_def, Measure.dirac_apply, indicator, hb] <;> ring

/-- Under the Gaussian null model with positive standard deviation and Poisson count of rate
`r`, the probability that the mean length is at least `μ − δ` is the standard one-tailed
confidence probability plus `P(K = 0) · (𝟙{μ − δ ≤ 0} − 1/2)`. The mean of no inserts is zero.

Sources: Wendl and Wilson (2009), Theorem 1, Eq. (3), Theorem 4, Eq. (8), and Corollary 5
(insertion interval). The correction for a deterministic empty-sample value is derived here. -/
theorem prob_le_meanLength_corrected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ} {r : ℝ≥0}
    (h : IsNullModel P K L μ s) (hs : 0 < s) (δ : ℝ) (hr : HasLaw K (poissonMeasure r) P) :
    P.real {ω | μ - δ ≤ meanLength K L ω} = confidenceProbOneTailed r s δ +
      (poissonMeasure r).real {0} * ((if μ - δ ≤ 0 then 1 else 0) - 1 / 2) := by
  have e := poisson_interval_split h hr (B := Ici (μ - δ)) measurableSet_Ici
    (f := samplingProbOneTailed s δ) fun _ hk hk' => cond_real_le_meanLength h hs hk hk' δ
  rw [show {ω | μ - δ ≤ meanLength K L ω} = meanLength K L ⁻¹' Ici (μ - δ) from rfl, e,
    confidenceProbOneTailed_eq_add]
  by_cases hb : μ - δ ≤ 0 <;> simp [measureReal_def, Measure.dirac_apply, indicator, hb] <;> ring

/-- Under the Gaussian null model with positive standard deviation and Poisson count of rate
`r`, the probability of the closed interval `[μ − δ, μ + δ]` for `δ ≥ 0` equals the symmetric
confidence probability plus the zero-count mass if the interval contains zero, and without that
mass otherwise. The mean of no inserts is zero.

Sources: Wendl and Wilson (2009), Theorem 1, Eq. (2), Theorem 4, Eq. (8), and Corollary 6.
The correction for a deterministic empty-sample value is derived here. -/
theorem prob_meanLength_mem_Icc_corrected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s δ : ℝ} {r : ℝ≥0}
    (h : IsNullModel P K L μ s) (hs : 0 < s) (hδ : 0 ≤ δ) (hr : HasLaw K (poissonMeasure r) P) :
    P.real {ω | meanLength K L ω ∈ Icc (μ - δ) (μ + δ)} = confidenceProbTwoTailed r s δ +
      (if (0 : ℝ) ∈ Icc (μ - δ) (μ + δ) then (poissonMeasure r).real {0} else 0) := by
  have e := poisson_interval_split h hr (B := Icc (μ - δ) (μ + δ)) measurableSet_Icc
    (f := samplingProbTwoTailed s δ) fun _ hk hk' => cond_real_meanLength_mem_Icc h hs hk hk' hδ
  rw [show {ω | meanLength K L ω ∈ Icc (μ - δ) (μ + δ)} =
      meanLength K L ⁻¹' Icc (μ - δ) (μ + δ) from rfl, e, confidenceProbTwoTailed_eq_tsum_succ]
  by_cases hb : (0 : ℝ) ∈ Icc (μ - δ) (μ + δ) <;>
    simp only [measureReal_def, Measure.dirac_apply, indicator, hb, ↓reduceIte, Pi.one_apply,
      ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero, zero_add, add_comm]

end Domains.Biology.Bioinformatics.InsertLength
