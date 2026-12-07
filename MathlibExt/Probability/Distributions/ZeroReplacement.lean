/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure

/-!
# Zero replacement of count distributions

The zero replacement of a measure `ν` on `ℕ` with overlooking probability `p ∈ [0, 1]` is the
measure `∑_{j ≥ 0} (p ν{0})ʲ ((1 - p) ν|_{0} + ν|_{ℕ ∖ {0}})`. For a probability law `ν`, it
describes a draw from `ν` in which a zero is overlooked with probability `p` and replaced by a fresh
draw from `ν`, until a value is retained: the `j`-th term accounts for `j` overlooked zeros followed
by a retained value. When `p ν{0} < 1`, summing the geometric series, it puts mass
`(1 - p) ν{0} / (1 - p ν{0})` at `0` and `ν{x} / (1 - p ν{0})` at each `x ≥ 1`, a zero-deflated
version of `ν`. For a negative binomial law with positive mean and `0 < p < 1`, the result is not
negative binomial with the same size.

## Main definitions

* `ProbabilityTheory.zeroReplacement p ν`: the measure
  `∑_{j ≥ 0} (p ν{0})ʲ ((1 - p) ν|_{0} + ν|_{ℕ ∖ {0}})`.

## Main results

* `zeroReplacement_singleton`: its masses, in `ℝ≥0∞`, for every measure `ν`.
* `zeroReplacement_real_singleton`: its masses, in `ℝ`, for a probability measure `ν` and `p < 1`.
* `zeroReplacement_negBinomialMeasure_ne`: for size `θ > 0`, mean `μ > 0` and `0 < p < 1`, zero
  replacement of the negative binomial law is no negative binomial law with size `θ`.
* `zeroReplacement_negBinomialMeasure_zero`: at mean `0` (all mass at `0`) and `p < 1`, zero
  replacement changes nothing.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-- **Zero replacement** of a measure `ν` on `ℕ` with overlooking probability `p ∈ [0, 1]`,
endpoints included: the measure `∑_{j ≥ 0} (p ν{0})ʲ ((1 - p) ν|_{0} + ν|_{ℕ ∖ {0}})`, where
`ν|_{0}` and `ν|_{ℕ ∖ {0}}` are the restrictions of `ν` to `{0}` and to `ℕ ∖ {0}`. For a probability
measure `ν` with `p ν{0} < 1` it is the law of the retained value when each zero drawn from `ν` is
overlooked with probability `p` and replaced by a fresh draw from `ν`, until a value is retained:
the `j`-th term accounts for `j` overlooked zeros followed by a retained value, a zero kept with
probability `1 - p` or a nonzero value. For every measure `ν`, finite or not, the formula defines a
measure.

The source's version: Lloyd-Smith deletes each zero of a negative binomial sample with probability
`p_z` and replaces it by another negative binomial variate, which is again replaced with
probability `p_z` if it is also zero, until each remaining zero has avoided replacement once.

Source: J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion
parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2)
(2007) e180 (the version read), Methods, section 2.1.3; the sum over overlooked zeros is derived
here. -/
noncomputable def zeroReplacement (p : I) (ν : Measure ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ => ((unitInterval.toNNReal p : ℝ≥0∞) * ν {0}) ^ j •
    ((unitInterval.toNNReal (σ p) : ℝ≥0∞) • ν.restrict {0} + ν.restrict {0}ᶜ)

/-- **Masses of a zero-replaced law.** For every measure `ν` on `ℕ`, every `p ∈ [0, 1]` and every
`x`, the zero replacement of `ν` puts mass `(1 - p ν{0})⁻¹ (1 - p) ν{0}` at `0` and
`(1 - p ν{0})⁻¹ ν{x}` at `x ≥ 1`, in `ℝ≥0∞`, with `(1 - p ν{0})⁻¹ = ∞` when `p ν{0} ≥ 1` and
`∞ · 0 = 0`.

Source: derived here, by summing the geometric series `∑ⱼ (p ν{0})ʲ = (1 - p ν{0})⁻¹`. -/
theorem zeroReplacement_singleton (p : I) (ν : Measure ℕ) (x : ℕ) :
    zeroReplacement p ν {x} = (1 - (unitInterval.toNNReal p : ℝ≥0∞) * ν {0})⁻¹ *
      (if x = 0 then (unitInterval.toNNReal (σ p) : ℝ≥0∞) * ν {0} else ν {x}) := by
  rw [zeroReplacement, Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [smul_apply, add_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton x)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  congr 1
  split_ifs with hx
  · subst hx
    simp
  · have h1 : ({x} : Set ℕ) ∩ {0} = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hx
    have h2 : ({x} : Set ℕ) ∩ {0}ᶜ = {x} := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, hx⟩
    rw [h1, h2]
    simp

/-- **Masses of a zero-replaced probability law.** For every probability measure `ν` on `ℕ`, every
`p ∈ [0, 1)` and every `x`, writing `πₓ = ν{x}`, the zero replacement of `ν` puts mass
`(1 - p) π₀ / (1 - p π₀)` at `0` and `πₓ / (1 - p π₀)` at `x ≥ 1`.

Source: derived here, from `zeroReplacement_singleton`. -/
theorem zeroReplacement_real_singleton (p : I) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hp : (p : ℝ) < 1) (x : ℕ) :
    (zeroReplacement p ν).real {x} =
      (if x = 0 then (1 - (p : ℝ)) * ν.real {0} else ν.real {x}) / (1 - p * ν.real {0}) := by
  have h0 : ν.real {0} ≤ 1 := measureReal_le_one
  have hlt : (p : ℝ) * ν.real {0} < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right p.2.1 h0) hp
  have hne : (unitInterval.toNNReal p : ℝ≥0∞) * ν {0} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have htoReal : ((unitInterval.toNNReal p : ℝ≥0∞) * ν {0}).toReal = p * ν.real {0} := by
    rw [ENNReal.toReal_mul, measureReal_def]
    rfl
  have hle : (unitInterval.toNNReal p : ℝ≥0∞) * ν {0} ≤ 1 := by
    rw [← ENNReal.ofReal_toReal hne, htoReal, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hlt.le
  rw [measureReal_def, zeroReplacement_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, htoReal, ENNReal.toReal_one, div_eq_inv_mul]
  congr 1
  split_ifs
  · rw [ENNReal.toReal_mul, measureReal_def]
    simp [unitInterval.coe_symm_eq]
  · rfl

private lemma negBinomialReal_one (θ μ : ℝ) :
    negBinomialReal θ μ 1 = θ * (θ / (θ + μ)) ^ θ * (μ / (θ + μ)) := by
  simp [negBinomialReal]

private lemma negBinomialReal_two (θ μ : ℝ) :
    negBinomialReal θ μ 2 = θ * (θ + 1) / 2 * (θ / (θ + μ)) ^ θ * (μ / (θ + μ)) ^ 2 := by
  simp [negBinomialReal, ascPochhammer_succ_eval]

/-- **A zero-replaced negative binomial law is not negative binomial with the same size.**
For size `θ > 0`, mean `μ > 0` and `p ∈ (0, 1)`, the zero replacement of the negative binomial
law with size `θ` and mean `μ` is not the negative binomial law with size `θ` and mean `μ'`, for
any `μ' ≥ 0`.

Source: derived here: the masses at `1` and `2` force `μ' = μ`, and the mass at `0`,
`(1 - p) π₀ / (1 - p π₀)`, differs from `π₀ = (θ / (θ + μ))^θ ∈ (0, 1)`. -/
theorem zeroReplacement_negBinomialMeasure_ne {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {μ' : ℝ} (hμ' : 0 ≤ μ') :
    zeroReplacement p (negBinomialMeasure θ μ) ≠ negBinomialMeasure θ μ' := by
  intro h
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ.le
  have e : ∀ x, (zeroReplacement p (negBinomialMeasure θ μ)).real {x} =
      negBinomialReal θ μ' x := fun x => by
    rw [h, negBinomialMeasure_real_singleton hθ hμ']
  simp only [zeroReplacement_real_singleton p _ hp1, negBinomialMeasure_real_singleton hθ hμ.le]
    at e
  set π0 := negBinomialReal θ μ 0 with hπ0
  have hd : 0 < 1 - (p : ℝ) * π0 := by
    have : (p : ℝ) * π0 < 1 := lt_of_le_of_lt (mul_le_of_le_one_right p.2.1 (by
      rw [hπ0, negBinomialReal_zero]
      exact Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).2 (by linarith)) hθ.le))
      hp1
    linarith
  have hπ0lt : π0 < 1 := by
    rw [hπ0, negBinomialReal_zero]
    exact Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).2 (by linarith)) hθ
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero] at e0 e1 e2
  rw [negBinomialReal_one, negBinomialReal_one] at e1
  rw [negBinomialReal_two, negBinomialReal_two] at e2
  set a := μ / (θ + μ) with ha
  set a' := μ' / (θ + μ') with ha'
  set Q := (θ / (θ + μ)) ^ θ with hQ
  set Q' := (θ / (θ + μ')) ^ θ with hQ'
  have hQpos : 0 < Q := Real.rpow_pos_of_pos (by positivity) θ
  have hapos : 0 < a := by positivity
  rw [div_eq_iff hd.ne'] at e0 e1 e2
  have haa : a = a' := by
    have h2 : (θ + 1) / 2 * (θ * Q * a) * a = (θ + 1) / 2 * (θ * Q * a) * a' := by
      linear_combination e2 - (θ + 1) / 2 * a' * e1
    have hne : (θ + 1) / 2 * (θ * Q * a) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne h2
  have hμμ : μ = μ' := by
    have hθμ' : 0 < θ + μ' := by linarith
    rw [ha, ha', div_eq_div_iff (by linarith) hθμ'.ne'] at haa
    have h : θ * (μ - μ') = 0 := by linear_combination haa
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  subst hμμ
  have hπ0pos : 0 < π0 := by
    rw [hπ0, negBinomialReal_zero]
    positivity
  have h : (p : ℝ) * ((1 - π0) * π0) = 0 := by linear_combination -e0
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith

/-- **Zero replacement of the point mass at `0`.** For size `θ > 0` and `p ∈ [0, 1)`, the zero
replacement of the negative binomial law with size `θ` and mean `0`, the point mass at `0`, is that
law itself.

Source: derived here, from `zeroReplacement_singleton`. -/
theorem zeroReplacement_negBinomialMeasure_zero {θ : ℝ} (hθ : 0 < θ) {p : I}
    (hp1 : (p : ℝ) < 1) :
    zeroReplacement p (negBinomialMeasure θ 0) = negBinomialMeasure θ 0 := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [zeroReplacement_singleton, negBinomialMeasure_singleton, negBinomialMeasure_singleton,
    negBinomialReal_mean_zero hθ, negBinomialReal_mean_zero hθ]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [↓reduceIte, ENNReal.ofReal_one, mul_one]
    have hsymm : ((unitInterval.toNNReal (σ p) : ℝ≥0) : ℝ≥0∞) =
        1 - (unitInterval.toNNReal p : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← unitInterval.toNNReal_add_toNNReal_symm p, ENNReal.coe_add,
        ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
    have hlt : (unitInterval.toNNReal p : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      simpa using hp1
    rw [hsymm]
    exact ENNReal.inv_mul_cancel (tsub_pos_of_lt hlt).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)
  · simp [hx.ne']

end ProbabilityTheory
