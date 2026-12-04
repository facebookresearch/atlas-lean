/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tail bounds for normalized chi-square mass

For independent chi-square variables `X` and `Y` of positive degrees `k` and `l`, we bound both
non-strict tails of `X / (X + Y)` at multiples of `k / (k + l)`. The upper event has probability
zero when its threshold reaches `1`. The proof uses the chi-square moment generating function
and the Chernoff argument in Sanjoy Dasgupta and Anupam Gupta, *An elementary proof of a theorem
of Johnson and Lindenstrauss*, Random Structures & Algorithms 22(1), 60–65 (2003), Lemma 2.2
(pp. 62–64), <https://doi.org/10.1002/rsa.10073>. This module treats the product law, not the
identification with a random projection.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

private theorem ae_chiSquareMeasure_pos (k : ℕ) : ∀ᵐ x ∂chiSquareMeasure k, 0 < x := by
  rw [ae_iff]
  have hIio : chiSquareMeasure k (Iio 0) = 0 := by
    rw [chiSquareMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  simp only [not_lt]
  change chiSquareMeasure k (Iic 0) = 0
  rw [← Iio_union_right]
  exact measure_union_null hIio (chiSquareMeasure_singleton k 0)

private theorem ae_chiSquare_prod_pos {k l : ℕ} :
    ∀ᵐ z ∂(chiSquareMeasure k).prod (chiSquareMeasure l), 0 < z.1 ∧ 0 < z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_chiSquareMeasure_pos k)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_chiSquareMeasure_pos l))

/-- Markov at level one for the product of the two exponential moments. -/
private theorem chiSquare_prod_tail_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {a b : ℝ} (ha : a < 1 / 2) (hb : b < 1 / 2) {s : Set (ℝ × ℝ)}
    (hs : ∀ᵐ z ∂(chiSquareMeasure k).prod (chiSquareMeasure l),
      z ∈ s → 0 ≤ a * z.1 + b * z.2) :
    (chiSquareMeasure k).prod (chiSquareMeasure l) s ≤
      ENNReal.ofReal (mgf id (chiSquareMeasure k) a * mgf id (chiSquareMeasure l) b) := by
  let := isProbabilityMeasure_chiSquareMeasure hk
  let := isProbabilityMeasure_chiSquareMeasure hl
  let μ := (chiSquareMeasure k).prod (chiSquareMeasure l)
  let A : ℝ × ℝ → ℝ := fun z => a * z.1 + b * z.2
  have hprod : (fun z => Real.exp (A z)) =
      fun z => Real.exp (a * z.1) * Real.exp (b * z.2) := by
    funext z
    exact Real.exp_add _ _
  have hInt' : Integrable (fun z => Real.exp (a * z.1) * Real.exp (b * z.2)) μ :=
    (integrable_exp_mul_chiSquareMeasure hk ha).mul_prod
      (integrable_exp_mul_chiSquareMeasure hl hb)
  have hInt : Integrable (fun z => Real.exp (1 * A z)) μ := by
    simpa only [one_mul, hprod] using hInt'
  have hmgf : mgf A μ 1 = mgf id (chiSquareMeasure k) a * mgf id (chiSquareMeasure l) b := by
    simp only [mgf, one_mul, hprod, id_eq]
    rw [integral_prod _ hInt']
    simp_rw [integral_const_mul, integral_mul_const]
  have hMarkov := measure_ge_le_exp_mul_mgf (X := A) 0 zero_le_one hInt
  simp only [mul_zero, Real.exp_zero, one_mul, hmgf] at hMarkov
  calc
    μ s ≤ μ {z | 0 ≤ A z} := measure_mono_ae hs
    _ = ENNReal.ofReal (μ.real {z | 0 ≤ A z}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hMarkov

-- The same signed tilt gives the lower and upper bounds; only the sign of the event changes.
private theorem chiSquareRatio_chernoff {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {β : ℝ} (hβ : 0 < β) (hfeas : β * k < (k : ℝ) + l) {s : Set (ℝ × ℝ)}
    (hs : ∀ᵐ z ∂(chiSquareMeasure k).prod (chiSquareMeasure l), z ∈ s →
      0 ≤ (1 - β) * (β * k * (z.1 + z.2) - ((k : ℝ) + l) * z.1)) :
    (chiSquareMeasure k).prod (chiSquareMeasure l) s ≤
      ENNReal.ofReal (β ^ ((k : ℝ) / 2) * (1 + (1 - β) * k / l) ^ ((l : ℝ) / 2)) := by
  let r : ℝ := (k : ℝ) + l - β * k
  have hr : 0 < r := sub_pos.mpr hfeas
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  let t := (1 - β) / (2 * β * r)
  have hden : 0 < 2 * β * r := by positivity
  have ha : 1 / 2 - t * (-r) = (1 / 2) / β := by
    dsimp [t]
    field_simp [hβ.ne', hr.ne']
    ring
  have hb : 1 / 2 - t * (β * k) = (1 / 2) * l / r := by
    dsimp [t, r]
    have hr' : (k : ℝ) + l - β * k ≠ 0 := hr.ne'
    field_simp [hβ.ne', hr']
    ring
  have ha' : t * (-r) < 1 / 2 := sub_pos.mp (ha ▸ by positivity)
  have hb' : t * (β * k) < 1 / 2 := sub_pos.mp (hb ▸ by positivity)
  have h := chiSquare_prod_tail_le hk hl ha' hb' (s := s) ?_
  · rw [mgf_chiSquareMeasure_of_lt hk ha', mgf_chiSquareMeasure_of_lt hl hb', ha, hb] at h
    have hbase₁ : (1 / 2 : ℝ) / (1 / 2 / β) = β := by
      field_simp [hβ.ne']
    have hbase₂ : (1 / 2 : ℝ) / (1 / 2 * l / r) = 1 + (1 - β) * k / l := by
      field_simp [hl'.ne', hr.ne']
      dsimp [r]
      ring
    simpa only [hbase₁, hbase₂] using h
  · filter_upwards [hs] with z hz hzs
    have heq : t * (-r) * z.1 + t * (β * k) * z.2 =
        (1 - β) * (β * k * (z.1 + z.2) - ((k : ℝ) + l) * z.1) / (2 * β * r) := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div]
      congr 1
      dsimp [r]
      ring
    rw [heq]
    exact div_nonneg (hz hzs) hden.le

public section

/-- For independent chi-square variables with positive degrees `k` and `l`, the probability that
the first block's fraction of the total mass is at most `β * k / (k + l)` is bounded by
$\beta^{k/2}(1 + (1-\beta)k/l)^{l/2}$, provided `0 < β < 1`.

Source: Dasgupta and Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
[DOI: 10.1002/rsa.10073](https://doi.org/10.1002/rsa.10073), Lemma 2.2(a). -/
theorem chiSquareRatio_measure_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | z.1 / (z.1 + z.2) ≤ β * k / ((k : ℝ) + l)} ≤
      ENNReal.ofReal (β ^ ((k : ℝ) / 2) * (1 + (1 - β) * k / l) ^ ((l : ℝ) / 2)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hd : 0 < (k : ℝ) + l := by positivity
  have hf : β * k < (k : ℝ) + l := by nlinarith
  refine chiSquareRatio_chernoff hk hl hβ hf ?_
  filter_upwards [ae_chiSquare_prod_pos (k := k) (l := l)] with z hz hzs
  have hcross := (div_le_div_iff₀ (add_pos hz.1 hz.2) hd).mp hzs
  rw [mul_comm z.1] at hcross
  exact mul_nonneg (sub_nonneg.mpr hβ₁.le) (sub_nonneg.mpr hcross)

/-- For independent chi-square variables with positive degrees `k` and `l`, the probability that
the first block's fraction of the total mass is at least `β * k / (k + l)` is bounded by
$\beta^{k/2}(1 + (1-\beta)k/l)^{l/2}$, provided `1 < β` and `β * k < k + l`.

Source: Dasgupta and Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
[DOI: 10.1002/rsa.10073](https://doi.org/10.1002/rsa.10073), Lemma 2.2(b). -/
theorem chiSquareRatio_measure_ge {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {β : ℝ} (hβ₁ : 1 < β) (hfeas : β * k < (k : ℝ) + l) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | β * k / ((k : ℝ) + l) ≤ z.1 / (z.1 + z.2)} ≤
      ENNReal.ofReal (β ^ ((k : ℝ) / 2) * (1 + (1 - β) * k / l) ^ ((l : ℝ) / 2)) := by
  have hd : 0 < (k : ℝ) + l := by positivity
  refine chiSquareRatio_chernoff hk hl (zero_lt_one.trans hβ₁) hfeas ?_
  filter_upwards [ae_chiSquare_prod_pos (k := k) (l := l)] with z hz hzs
  have hcross := (div_le_div_iff₀ hd (add_pos hz.1 hz.2)).mp hzs
  rw [mul_comm z.1] at hcross
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hβ₁.le) (sub_nonpos.mpr hcross)

/-- For independent chi-square variables with positive degrees `k` and `l`, a threshold at or
above `1` for the first block's fraction of the total mass has zero upper-tail probability.
In particular this covers `k + l ≤ β * k` at the level `β * k / (k + l)`. -/
theorem chiSquareRatio_measure_ge_eq_zero {k l : ℕ} {c : ℝ} (hc : 1 ≤ c) :
    (chiSquareMeasure k).prod (chiSquareMeasure l) {z | c ≤ z.1 / (z.1 + z.2)} = 0 := by
  apply nonpos_iff_eq_zero.mp
  calc
    _ ≤ (chiSquareMeasure k).prod (chiSquareMeasure l) ∅ := by
      apply measure_mono_ae
      filter_upwards [ae_chiSquare_prod_pos (k := k) (l := l)] with z hz hzs
      have hlt : z.1 / (z.1 + z.2) < 1 :=
        (div_lt_one (add_pos hz.1 hz.2)).mpr (lt_add_of_pos_right _ hz.2)
      exact (hlt.not_ge (hc.trans hzs)).elim
    _ = 0 := measure_empty

private theorem chiSquareRatio_product_le_exp {k l : ℕ} (hl : 0 < l) {β : ℝ}
    (hβ : 0 < β) (hfeas : β * k < (k : ℝ) + l) :
    β ^ ((k : ℝ) / 2) * (1 + (1 - β) * k / l) ^ ((l : ℝ) / 2) ≤
      Real.exp ((k : ℝ) / 2 * (1 - β + Real.log β)) := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  let u : ℝ := 1 + (1 - β) * k / l
  have hu : 0 < u := by
    have heq : u = ((k : ℝ) + l - β * k) / l := by
      dsimp [u]
      field_simp [hl'.ne']
      ring
    rw [heq]
    exact div_pos (sub_pos.mpr hfeas) hl'
  change β ^ ((k : ℝ) / 2) * u ^ ((l : ℝ) / 2) ≤ _
  rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos hu, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ Real.log β * ((k : ℝ) / 2) + (u - 1) * ((l : ℝ) / 2) := by
      gcongr
      exact Real.log_le_sub_one_of_pos hu
    _ = _ := by
      dsimp [u]
      field_simp [hl'.ne']
      ring

/-- For independent chi-square variables with positive degrees `k` and `l` and `0 < β < 1`,
the probability that the first block's fraction of the total mass is at most `β * k / (k + l)`
is bounded by $\exp((k/2)(1-\beta+\log\beta))$, as in Dasgupta–Gupta, Lemma 2.2(a). -/
theorem chiSquareRatio_measure_le_exp {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | z.1 / (z.1 + z.2) ≤ β * k / ((k : ℝ) + l)} ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) / 2 * (1 - β + Real.log β))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  exact (chiSquareRatio_measure_le hk hl hβ hβ₁).trans
    (ENNReal.ofReal_le_ofReal (chiSquareRatio_product_le_exp hl hβ (by nlinarith)))

/-- For independent chi-square variables with positive degrees `k` and `l` and `1 < β`, the
probability that the first block's fraction of the total mass is at least `β * k / (k + l)` is
bounded by $\exp((k/2)(1-\beta+\log\beta))$, as in Dasgupta–Gupta, Lemma 2.2(b). No upper
restriction on `β` is needed: at and above threshold `1` the event has probability zero. -/
theorem chiSquareRatio_measure_ge_exp {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {β : ℝ} (hβ₁ : 1 < β) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | β * k / ((k : ℝ) + l) ≤ z.1 / (z.1 + z.2)} ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) / 2 * (1 - β + Real.log β))) := by
  by_cases h : β * k < (k : ℝ) + l
  · exact (chiSquareRatio_measure_ge hk hl hβ₁ h).trans
      (ENNReal.ofReal_le_ofReal (chiSquareRatio_product_le_exp hl (zero_lt_one.trans hβ₁) h))
  · have hd : 0 < (k : ℝ) + l := by positivity
    have hc : 1 ≤ β * k / ((k : ℝ) + l) := by
      rw [le_div_iff₀ hd, one_mul]
      exact le_of_not_gt h
    rw [chiSquareRatio_measure_ge_eq_zero hc]
    exact bot_le

private theorem log_one_sub_le_quadratic {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Real.log (1 - ε) ≤ -ε - ε ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => Real.log (1 - x) + x + x ^ 2 / 2
  have hD (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : HasDerivAt f (-(x ^ 2) / (1 - x)) x := by
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hlog := ((hasDerivAt_id x).const_sub (1 : ℝ)).log hx'.ne'
    have hadd := (hlog.add (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)
    convert hadd using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hx'.ne']
      ring
  have hanti : AntitoneOn f (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hD x hx').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (sub_nonneg.mpr hx'.2.le)
  have h := hanti (by norm_num : (0 : ℝ) ∈ Ico 0 1) ⟨hε₀, hε₁⟩ hε₀
  dsimp [f] at h
  norm_num at h
  linarith

private theorem log_one_add_le_cubic_for_chiSquareRatio {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (1 + ε) ≤ ε - ε ^ 2 / 2 + ε ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hD (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivAt f (x ^ 3 / (1 + x)) x := by
    have hx' : 0 < (1 : ℝ) + x := add_pos_of_pos_of_nonneg one_pos hx
    have hlog := ((hasDerivAt_id x).const_add (1 : ℝ)).log (by simpa using hx'.ne')
    have hpoly := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    convert hpoly.sub hlog using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hx'.ne']
      ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hD x hx').deriv]
      positivity
  have h := hmono (by norm_num : (0 : ℝ) ∈ Ici 0) hε hε
  dsimp [f] at h
  norm_num at h
  linarith

/-- Let `X` and `Y` be independent chi-square variables with positive integer degrees `k` and `l`,
respectively, and put `R = X / (X + Y)`. For `0 < ε < 1`, the probability of
`R ≤ (1 - ε) * k / (k + l)` is at most `exp (-k * ε² / 4)`.

See Dasgupta and Gupta,
[proof of Theorem 2.1, p. 62](https://cseweb.ucsd.edu/~dasgupta/papers/jl.pdf). -/
theorem chiSquareRatio_measure_le_one_sub {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | z.1 / (z.1 + z.2) ≤ (1 - ε) * k / ((k : ℝ) + l)} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * ε ^ 2 / 4)) := by
  refine (chiSquareRatio_measure_le_exp hk hl (sub_pos.mpr hε₁) (by linarith)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  calc
    _ ≤ (k : ℝ) / 2 * (1 - (1 - ε) + (-ε - ε ^ 2 / 2)) := by
      gcongr
      exact log_one_sub_le_quadratic hε₀.le hε₁
    _ = _ := by ring

/-- Let `X` and `Y` be independent chi-square variables with positive integer degrees `k` and `l`,
respectively, and put `R = X / (X + Y)`. For `0 < ε`, the probability of
`R ≥ (1 + ε) * k / (k + l)` is at most `exp (-(k / 2) * (ε² / 2 - ε³ / 3))`.
The bound is useful in particular for `0 < ε < 1`.

See Dasgupta and Gupta,
[proof of Theorem 2.1, p. 62](https://cseweb.ucsd.edu/~dasgupta/papers/jl.pdf). -/
theorem chiSquareRatio_measure_ge_one_add {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) :
    (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | (1 + ε) * k / ((k : ℝ) + l) ≤ z.1 / (z.1 + z.2)} ≤
      ENNReal.ofReal (Real.exp (-((k : ℝ) / 2) * (ε ^ 2 / 2 - ε ^ 3 / 3))) := by
  refine (chiSquareRatio_measure_ge_exp hk hl (by linarith)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  calc
    _ ≤ (k : ℝ) / 2 * (1 - (1 + ε) + (ε - ε ^ 2 / 2 + ε ^ 3 / 3)) := by
      gcongr
      exact log_one_add_le_cubic_for_chiSquareRatio hε.le
    _ = _ := by ring

end

end ProbabilityTheory
