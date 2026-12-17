/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The largest and second-largest of finitely many independent real values

For a finite family `b : ι → ℝ` (in the auction application, a bid profile), `highestBid b` is
the largest value and `secondHighestBid b` the largest `min (b i) (b j)` over two distinct
indices, so a tie for the top counts twice. Both are clamped below at `0`, and are `0` for an
empty family, respectively for a family with fewer than two members. The clamp preserves the
comparisons `t < highestBid b`, `t < secondHighestBid b` for `t ≥ 0` and `p ≤ highestBid b` for
`p > 0`; it does not preserve the inclusive event `0 ≤ highestBid b` when every value is
negative, which always holds after clamping.

Under the product law `Measure.pi μ` of probability laws `μ i` on `ℝ`, that is for independent
values with arbitrary, possibly different, marginals (atoms allowed):

* `pi_highestBid_lt`: `P(highestBid < p) = ∏ μ i (Iio p)` for `p > 0`, the left limit at `p` of
  the distribution function of the largest value; `pi_le_highestBid` is its complement
  `P(p ≤ highestBid)`. At an atom this differs from the distribution function `P(highestBid ≤ p)`.
* `pi_secondHighestBid_le`: the distribution function of the second-largest value,
  `P(secondHighestBid ≤ t) = ∏ Fᵢ + ∑ᵢ (1 - Fᵢ) ∏_{j ≠ i} Fⱼ` with `Fᵢ = μ i (Iic t)`, for
  `t ≥ 0`: at most one value exceeds `t`. `pi_lt_secondHighestBid_eq` is its real complement.
* `le_prod_add_sum_of_le_prod`: for numbers `Fᵢ ∈ [0, 1]` with `0 < c ≤ ∏ Fᵢ`,
  `c (1 - log c) ≤ ∏ Fᵢ + ∑ᵢ (1 - Fᵢ) ∏_{j ≠ i} Fⱼ`. With `Fᵢ = μ i (Iic t)` at a common
  threshold `t ≥ 0`, the right side is the second-largest value's distribution function for
  independent values; for `t < 0` it need not be, since the clamped value is never below `0`.
* `pi_lt_secondHighestBid_ge`, `pi_le_highestBid_ge`: explicit lower bounds for the strict upper
  tail `P(x < secondHighestBid)` at `x ≥ 0` and for `P(x ≤ highestBid)` at `x > 0`, when the
  marginal values `μ i (Iic x)`, respectively `μ i (Iio x)`, have the form `1 / (1 + yᵢ)` with
  `yᵢ ≥ 0`.

The joint law matters: for two values equal to one fair bit, the probabilities differ from the
independent formulas. The second-order bound is the step `D₂ ≥ D₁ (1 - log D₁)` of Y. Jin,
P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", *SIAM Journal on
Computing*, doi:10.1137/19M126178X, §4.1 of the author version arXiv:1804.00480v2 (2020), which
motivates this file; nothing here uses an auction.
-/

open MeasureTheory Finset Real
open scoped ENNReal NNReal

namespace MathlibExt.Probability.OrderStatistics

variable {ι : Type*} [Fintype ι]

/-- The largest value of a finite family, clamped below at `0` (`0` for an empty family). -/
noncomputable def highestBid (b : ι → ℝ) : ℝ :=
  ((univ.sup fun i => (b i).toNNReal : ℝ≥0) : ℝ)

open scoped Classical in
/-- The second-largest value of a finite family: the largest `min (b i) (b j)` over two distinct
indices, clamped below at `0` (`0` with fewer than two members). Ties count twice. -/
noncomputable def secondHighestBid (b : ι → ℝ) : ℝ :=
  ((univ.offDiag.sup fun ij : ι × ι => (min (b ij.1) (b ij.2)).toNNReal : ℝ≥0) : ℝ)

lemma highestBid_nonneg (b : ι → ℝ) : 0 ≤ highestBid b := NNReal.coe_nonneg _

lemma secondHighestBid_nonneg (b : ι → ℝ) : 0 ≤ secondHighestBid b := NNReal.coe_nonneg _

private lemma lt_coe_iff {x : ℝ} {s : ℝ≥0} (hx : 0 ≤ x) : x < (s : ℝ) ↔ x.toNNReal < s := by
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx]

lemma lt_highestBid_iff {b : ι → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    x < highestBid b ↔ ∃ i, x < b i := by
  unfold highestBid
  rw [lt_coe_iff hx, Finset.lt_sup_iff]
  simp only [mem_univ, true_and, Real.toNNReal_lt_toNNReal_iff_of_nonneg hx]

lemma le_highestBid_iff {b : ι → ℝ} {p : ℝ} (hp : 0 < p) :
    p ≤ highestBid b ↔ ∃ i, p ≤ b i := by
  unfold highestBid
  rw [← Real.toNNReal_le_iff_le_coe, Finset.le_sup_iff (by simpa using hp)]
  simp only [mem_univ, true_and, Real.toNNReal_le_toNNReal_iff', not_le.mpr hp, or_false]

lemma lt_secondHighestBid_iff {b : ι → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    x < secondHighestBid b ↔ ∃ i j, i ≠ j ∧ x < b i ∧ x < b j := by
  unfold secondHighestBid
  rw [lt_coe_iff hx, Finset.lt_sup_iff]
  simp only [mem_offDiag, mem_univ, true_and, Real.toNNReal_lt_toNNReal_iff_of_nonneg hx,
    lt_min_iff, Prod.exists]

lemma secondHighestBid_le_highestBid (b : ι → ℝ) : secondHighestBid b ≤ highestBid b := by
  unfold secondHighestBid highestBid
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun ij _ => ?_)
  exact (Real.toNNReal_le_toNNReal (min_le_left _ _)).trans
    (Finset.le_sup (f := fun i => (b i).toNNReal) (mem_univ ij.1))

lemma continuous_highestBid : Continuous (highestBid : (ι → ℝ) → ℝ) := by
  have : (highestBid : (ι → ℝ) → ℝ) =
      fun b => (((univ.sup fun i => fun b : ι → ℝ => (b i).toNNReal) b : ℝ≥0) : ℝ) := by
    funext b; simp [highestBid, Finset.sup_apply]
  rw [this]
  exact NNReal.continuous_coe.comp (Continuous.finset_sup fun i _ =>
    continuous_real_toNNReal.comp (continuous_apply i))

lemma continuous_secondHighestBid : Continuous (secondHighestBid : (ι → ℝ) → ℝ) := by
  have : (secondHighestBid : (ι → ℝ) → ℝ) =
      fun b => (((univ.offDiag.sup fun ij : ι × ι =>
        fun b : ι → ℝ => (min (b ij.1) (b ij.2)).toNNReal) b : ℝ≥0) : ℝ) := by
    funext b; simp [secondHighestBid, Finset.sup_apply]
  rw [this]
  exact NNReal.continuous_coe.comp (Continuous.finset_sup fun ij _ =>
    continuous_real_toNNReal.comp ((continuous_apply ij.1).min (continuous_apply ij.2)))

lemma measurable_highestBid : Measurable (highestBid : (ι → ℝ) → ℝ) :=
  continuous_highestBid.measurable

lemma measurable_secondHighestBid : Measurable (secondHighestBid : (ι → ℝ) → ℝ) :=
  continuous_secondHighestBid.measurable

/-- For `p > 0`, the largest value is below `p` iff every value is strictly below `p`. -/
lemma setOf_highestBid_lt {p : ℝ} (hp : 0 < p) :
    {b : ι → ℝ | highestBid b < p} = Set.univ.pi fun _ => Set.Iio p := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iio, true_implies]
  rw [← not_le, le_highestBid_iff hp]
  push Not
  rfl

/-- For `t ≥ 0`, the second-largest value is at most `t` iff no value exceeds `t`, or exactly
the value at index `i` does. -/
lemma setOf_secondHighestBid_le [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) :
    {b : ι → ℝ | secondHighestBid b ≤ t} =
      (Set.univ.pi fun _ => Set.Iic t) ∪
        ⋃ i, Set.univ.pi fun j => if j = i then Set.Ioi t else Set.Iic t := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Iic, Set.mem_iUnion]
  rw [← not_lt, lt_secondHighestBid_iff ht]
  constructor
  · intro h
    by_cases hex : ∃ i, t < b i
    · obtain ⟨i, hi⟩ := hex
      refine Or.inr ⟨i, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simp only [hji, ite_false, Set.mem_Iic]
        by_contra hj
        exact h ⟨i, j, Ne.symm hji, hi, lt_of_not_ge hj⟩
    · push Not at hex
      exact Or.inl hex
  · rintro (h | ⟨i, h⟩) ⟨k, l, hkl, hk, hl⟩
    · exact absurd (h k) (not_le.2 hk)
    · have hk' := h k
      have hl' := h l
      by_cases hki : k = i
      · subst hki
        simp only [Ne.symm hkl, ite_false, Set.mem_Iic] at hl'
        exact absurd hl' (not_le.2 hl)
      · simp only [hki, ite_false, Set.mem_Iic] at hk'
        exact absurd hk' (not_le.2 hk)

variable (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- Under the product law, for `p > 0`, `P(highestBid < p) = ∏ μ i (Iio p)`: the left limit at
`p` of the distribution function of the largest value. -/
theorem pi_highestBid_lt {p : ℝ} (hp : 0 < p) :
    Measure.pi μ {b | highestBid b < p} = ∏ i, μ i (Set.Iio p) := by
  rw [setOf_highestBid_lt hp, Measure.pi_pi]

/-- Under the product law, for `t ≥ 0`, the distribution function of the second-largest value is
`P(secondHighestBid ≤ t) = ∏ Fᵢ + ∑ᵢ P(bᵢ > t) ∏_{j ≠ i} Fⱼ` with `Fᵢ = P(bᵢ ≤ t)`. -/
theorem pi_secondHighestBid_le [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {b | secondHighestBid b ≤ t} =
      ∏ i, μ i (Set.Iic t) + ∑ i, μ i (Set.Ioi t) * ∏ j ∈ univ.erase i, μ j (Set.Iic t) := by
  classical
  rw [setOf_secondHighestBid_le ht]
  have hmeasA : ∀ i : ι, MeasurableSet
      (Set.univ.pi fun j => if j = i then Set.Ioi t else Set.Iic t) := fun i =>
    MeasurableSet.univ_pi fun j => by
      split_ifs
      · exact measurableSet_Ioi
      · exact measurableSet_Iic
  rw [measure_union, measure_iUnion, tsum_fintype, Measure.pi_pi]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.pi_pi, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    simp only [ite_true]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.1 hj).1]
  · intro i k hik
    refine Set.disjoint_left.2 fun b hbi hbk => ?_
    have h1 := hbi i (Set.mem_univ _)
    have h2 := hbk i (Set.mem_univ _)
    simp only [ite_true, Set.mem_Ioi, hik, ite_false, Set.mem_Iic] at h1 h2
    exact absurd h2 (not_le.2 h1)
  · exact hmeasA
  · refine Set.disjoint_left.2 fun b hb hU => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
    have h1 := hb i (Set.mem_univ _)
    have h2 := hi i (Set.mem_univ _)
    simp only [ite_true, Set.mem_Ioi, Set.mem_Iic] at h1 h2
    exact absurd h1 (not_le.2 h2)
  · exact MeasurableSet.iUnion hmeasA


/-- Under the product law, for `p > 0`, `P(p ≤ highestBid) = 1 - ∏ μ i (Iio p)`, the complement
of `pi_highestBid_lt`. -/
lemma pi_le_highestBid {p : ℝ} (hp : 0 < p) :
    Measure.pi μ {b | p ≤ highestBid b} = 1 - ∏ i, μ i (Set.Iio p) := by
  have hc : {b : ι → ℝ | p ≤ highestBid b} = {b | highestBid b < p}ᶜ := by
    ext b; simp
  rw [hc, prob_compl_eq_one_sub (measurableSet_lt measurable_highestBid measurable_const),
    pi_highestBid_lt μ hp]

/-- Under the product law, for `t ≥ 0` and with `Fᵢ = μ i (Iic t)`, the strict upper tail of the
second-largest value is `P(t < secondHighestBid) = 1 - (∏ Fᵢ + ∑ᵢ (1 - Fᵢ) ∏_{j ≠ i} Fⱼ)`. -/
theorem pi_lt_secondHighestBid_eq [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {b | t < secondHighestBid b} = ENNReal.ofReal (1 -
      ((∏ i, (μ i (Set.Iic t)).toReal) + ∑ i, (1 - (μ i (Set.Iic t)).toReal) *
        ∏ j ∈ univ.erase i, (μ j (Set.Iic t)).toReal)) := by
  classical
  have hIoi : ∀ i, (μ i (Set.Ioi t)).toReal = 1 - (μ i (Set.Iic t)).toReal := fun i => by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hD2 : (Measure.pi μ {b | secondHighestBid b ≤ t}).toReal =
      (∏ i, (μ i (Set.Iic t)).toReal) + ∑ i, (1 - (μ i (Set.Iic t)).toReal) *
        ∏ j ∈ univ.erase i, (μ j (Set.Iic t)).toReal := by
    rw [pi_secondHighestBid_le μ ht, ENNReal.toReal_add, ENNReal.toReal_prod,
      ENNReal.toReal_sum]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_prod, hIoi]
    · intro i _
      exact ENNReal.mul_ne_top (measure_ne_top _ _)
        (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)
    · exact ENNReal.prod_ne_top fun j _ => measure_ne_top _ _
    · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _)
        (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)
  have hset : {b : ι → ℝ | t < secondHighestBid b} = {b | secondHighestBid b ≤ t}ᶜ := by
    ext b; simp
  have hmeas : MeasurableSet {b : ι → ℝ | secondHighestBid b ≤ t} :=
    measurableSet_le measurable_secondHighestBid measurable_const
  rw [hset, prob_compl_eq_one_sub hmeas, ← ENNReal.ofReal_toReal (a := 1 - _)
    (ENNReal.sub_ne_top ENNReal.one_ne_top), ENNReal.toReal_sub_of_le prob_le_one
    ENNReal.one_ne_top, ENNReal.toReal_one, hD2]

/-- `d(y) = y (1 - log y)` is monotone on `(0, 1]`. -/
lemma mul_one_sub_log_le {c D : ℝ} (hc : 0 < c) (hcD : c ≤ D) (hD1 : D ≤ 1) :
    c * (1 - Real.log c) ≤ D * (1 - Real.log D) := by
  have hD : 0 < D := hc.trans_le hcD
  have h1 : Real.log (D / c) ≤ D / c - 1 := Real.log_le_sub_one_of_pos (div_pos hD hc)
  have h2 : Real.log (D / c) = Real.log D - Real.log c := Real.log_div hD.ne' hc.ne'
  have h3 : Real.log D ≤ 0 := Real.log_nonpos hD.le hD1
  have h4 : c * (D / c - 1) = D - c := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_nonneg (sub_nonneg.2 hcD) (neg_nonneg.2 h3)]

/-- The second-order bound of Jin–Lu–Tang–Xiao §4.1, as a numerical inequality: for `Fᵢ ∈ [0, 1]`
with `0 < c ≤ ∏ Fᵢ`, `c (1 - log c) ≤ ∏ Fᵢ + ∑ᵢ (1 - Fᵢ) ∏_{j ≠ i} Fⱼ`. For independent values
with `Fᵢ = P(bᵢ ≤ t)` at a common threshold `t ≥ 0`, the right side is the distribution function
of the second-largest value at `t` (`pi_secondHighestBid_le`). -/
theorem le_prod_add_sum_of_le_prod [DecidableEq ι] (F : ι → ℝ) (hF0 : ∀ i, 0 ≤ F i)
    (hF1 : ∀ i, F i ≤ 1) {c : ℝ} (hc : 0 < c) (hcF : c ≤ ∏ i, F i) :
    c * (1 - Real.log c) ≤
      (∏ i, F i) + ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j := by
  classical
  set D := ∏ i, F i with hDdef
  have hD : 0 < D := hc.trans_le hcF
  have hFpos : ∀ i, 0 < F i := fun i => by
    rcases (hF0 i).lt_or_eq with h | h
    · exact h
    · exact absurd (Finset.prod_eq_zero (mem_univ i) h.symm) (by rw [← hDdef]; exact hD.ne')
  have hD1 : D ≤ 1 := Finset.prod_le_one₀ (fun i _ => hF0 i) fun i _ => hF1 i
  have herase : ∀ i, ∏ j ∈ univ.erase i, F j = D / F i := fun i =>
    eq_div_of_mul_eq (hFpos i).ne' (by rw [mul_comm, Finset.mul_prod_erase univ F (mem_univ i)])
  have hterm : ∀ i, D * (-Real.log (F i)) ≤ (1 - F i) * ∏ j ∈ univ.erase i, F j := by
    intro i
    rw [herase i]
    have hl : Real.log (F i)⁻¹ ≤ (F i)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 (hFpos i))
    rw [Real.log_inv] at hl
    have : (1 - F i) * (D / F i) = D * ((F i)⁻¹ - 1) := by
      calc (1 - F i) * (D / F i) = D * (F i)⁻¹ - D * (F i * (F i)⁻¹) := by ring
        _ = D * ((F i)⁻¹ - 1) := by rw [mul_inv_cancel₀ (hFpos i).ne', mul_one]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hl hD.le
  have hsum : D * (-Real.log D) ≤ ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j := by
    rw [hDdef, Real.log_prod (fun i _ => (hFpos i).ne'), ← hDdef, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hmono := mul_one_sub_log_le hc hcF hD1
  nlinarith


lemma one_div_one_add_le_exp {y : ℝ} (hy : 0 ≤ y) : 1 / (1 + y) ≤ Real.exp (-y + y ^ 2) := by
  have h1 : 0 < 1 + y := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos h1
  have h2 : y - y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
    have h3 : (1 + y)⁻¹ ≤ 1 - y + y ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1]; nlinarith [pow_nonneg hy 3]
    linarith
  rw [one_div, ← Real.exp_log (inv_pos.2 h1), Real.log_inv]
  exact Real.exp_le_exp.2 (by linarith)


lemma prod_one_div_le_exp (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, 1 / (1 + y i) ≤ Real.exp (-(∑ i, y i) + ∑ i, y i ^ 2) := by
  rw [show -(∑ i, y i) + ∑ i, y i ^ 2 = ∑ i, (-y i + y i ^ 2) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib], Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by have := hy i; positivity)
    fun i _ => one_div_one_add_le_exp (hy i)

lemma exp_le_prod_one_div (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    Real.exp (-(∑ i, y i)) ≤ ∏ i, 1 / (1 + y i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
    fun i _ => by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith [hy i]) (by linarith [Real.add_one_le_exp (y i)])

/-- An algebraic identity for `yᵢ ≥ 0`: with `Fᵢ = 1/(1 + yᵢ)`,
`∏ Fᵢ + ∑ᵢ (1 - Fᵢ) ∏_{j ≠ i} Fⱼ = (∏ Fᵢ)(1 + ∑ yᵢ)`. For independent values with
`P(bᵢ ≤ t) = Fᵢ` at a common threshold `t ≥ 0`, the left side is the second-largest value's
distribution function at `t`. -/
lemma secondCDF_eq [DecidableEq ι] (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∏ i, 1 / (1 + y i)) + ∑ i, (1 - 1 / (1 + y i)) * ∏ j ∈ univ.erase i, 1 / (1 + y j) =
      (∏ i, 1 / (1 + y i)) * (1 + ∑ i, y i) := by
  have hpos : ∀ i, 0 < 1 + y i := fun i => by linarith [hy i]
  have herase : ∀ i, ∏ j ∈ univ.erase i, 1 / (1 + y j) = (∏ j, 1 / (1 + y j)) * (1 + y i) :=
    fun i => by
      rw [← Finset.mul_prod_erase univ (fun j => 1 / (1 + y j)) (mem_univ i)]
      field_simp [(hpos i).ne']
  simp_rw [herase]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [(hpos i).ne']
  ring


/-- Under the product law, for `x ≥ 0` and `μ i (Iic x) = 1/(1 + yᵢ)` with `yᵢ ≥ 0`, let
`S = ∑ yᵢ` and `Q = ∑ yᵢ²`. Then `P(x < secondHighestBid) ≥ max(0, 1 - exp(-S + Q)(1 + S))`. -/
lemma pi_lt_secondHighestBid_ge {x : ℝ} (hx : 0 ≤ x) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hF : ∀ i, (μ i (Set.Iic x)).toReal = 1 / (1 + y i)) :
    ENNReal.ofReal (1 - Real.exp (-(∑ i, y i) + ∑ i, y i ^ 2) * (1 + ∑ i, y i)) ≤
      Measure.pi μ {b | x < secondHighestBid b} := by
  classical
  rw [pi_lt_secondHighestBid_eq μ hx]
  simp_rw [hF]
  rw [secondCDF_eq y hy]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS : 0 ≤ 1 + ∑ i, y i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ univ) => hy i; linarith
  nlinarith [mul_le_mul_of_nonneg_right (prod_one_div_le_exp y hy) hS]

/-- Under the product law, for `x > 0` and `μ i (Iio x) = 1/(1 + yᵢ)` with `yᵢ ≥ 0` (strict lower
tails), let `S = ∑ yᵢ` and `Q = ∑ yᵢ²`. Then `P(x ≤ highestBid) ≥ max(0, 1 - exp(-S + Q))`. -/
lemma pi_le_highestBid_ge {x : ℝ} (hx : 0 < x) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hG : ∀ i, (μ i (Set.Iio x)).toReal = 1 / (1 + y i)) :
    ENNReal.ofReal (1 - Real.exp (-(∑ i, y i) + ∑ i, y i ^ 2)) ≤
      Measure.pi μ {b | x ≤ highestBid b} := by
  rw [pi_le_highestBid μ hx]
  have hQ : ∏ i, μ i (Set.Iio x) ≤ 1 := Finset.prod_le_one fun i _ => prob_le_one
  rw [← ENNReal.ofReal_toReal (a := 1 - _) (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.toReal_sub_of_le hQ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_prod]
  simp_rw [hG]
  exact ENNReal.ofReal_le_ofReal (by linarith [prod_one_div_le_exp y hy])

end MathlibExt.Probability.OrderStatistics
