/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.SetBernoulli
public import MathlibExt.Probability.Concentration.Bernstein

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weighted Chernoff inequality

Let `c i ≥ 0` be weights bounded by `C` and let `X i` be independent random variables with
values in `{0, 1}`. The weighted sum `X = ∑ i, c i * X i` concentrates around its mean:
`P(|X - E X| ≥ t) ≤ 2 exp (-t² / (2 C (E X + t / 3)))`.

The bound follows from Bernstein's inequality (`bernstein_inequality`): the centered summands
`c i * X i - E[c i * X i]` are bounded by `C` and have variance at most `C * E[c i * X i]`.

Sources:
- [F. Chung and L. Lu, *Connected components in random graphs with given expected degree sequences*
  (§2, Lemma 2.1, (2.1) and (2.2))][chung2002connected], which bounds the two tails with the
  variance proxy `∑ i, c i ^ 2 * p i` (at most `C * E X`) in place of `C * E X`.
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.1)][kang2023efl], stated as the weighted Chernoff inequality with only the
  two-sided bound.

## Main statements

* `weighted_chernoff_upper`, `weighted_chernoff_lower`: the one-sided bounds.
* `weighted_chernoff`: the two-sided bound.
* `weighted_chernoff_pi_bernoulli`: the two-sided bound for the random set `{i | ω i}` when each
  `i` is kept independently with probability `p i`.
* `weighted_chernoff_setBernoulli`: the two-sided bound for a weighted count of the random subset
  `setBer(u, p)` of a finite set `u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

namespace MathlibExt.Probability.WeightedChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Bernstein's inequality without positivity side conditions, over any finite index -/

private lemma ae_eq_zero_of_sum_integral_sq_le_nonpos {n : ℕ} {M V : ℝ} {Y : Fin n → Ω → ℝ}
    [IsProbabilityMeasure P] (hYm : ∀ i, Measurable (Y i))
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (hvar : ∑ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ V) (hV : V ≤ 0)
    (i : Fin n) : ∀ᵐ ω ∂P, Y i ω = 0 := by
  have hσ0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ ∫ ω, (Y j ω) ^ 2 ∂P :=
    fun j _ => integral_nonneg fun ω => sq_nonneg _
  have heach := (Finset.sum_eq_zero_iff_of_nonneg hσ0).mp
    (le_antisymm (hvar.trans hV) (Finset.sum_nonneg hσ0)) i (Finset.mem_univ i)
  have hint : Integrable (fun ω => (Y i ω) ^ 2) P :=
    (MemLp.of_bound (hYm i).aestronglyMeasurable M (hbdd i)).integrable_sq
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Y i ω)) hint).mp heach]
    with ω hω
  simpa using hω

/-- One-sided Bernstein bound with only `0 ≤ M` and `0 ≤ t` assumed. -/
private lemma bernstein_upper_fin {n : ℕ} {M V t : ℝ} [IsProbabilityMeasure P] (hM : 0 ≤ M)
    (ht : 0 ≤ t) {Y : Fin n → Ω → ℝ} (hY : iIndepFun Y P) (hYm : ∀ i, Measurable (Y i))
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M)
    (hvar : ∑ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ V) :
    P.real {ω | t ≤ ∑ i, Y i ω} ≤ Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · calc P.real _ ≤ 1 := measureReal_le_one
      _ = _ := by simp
  by_cases hpos : 0 < M ∧ 0 < V
  · exact bernstein_one_sided hpos.1 hpos.2 htpos hY hYm hmean hbdd hvar
  have h0 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 := by
    intro i
    by_cases hM0 : M = 0
    · filter_upwards [hbdd i] with ω hω
      rw [hM0] at hω
      exact abs_nonpos_iff.mp hω
    · exact ae_eq_zero_of_sum_integral_sq_le_nonpos hYm hbdd hvar
        (not_lt.mp fun hV => hpos ⟨lt_of_le_of_ne hM (Ne.symm hM0), hV⟩) i
  have hnull : P {ω | t ≤ ∑ i, Y i ω} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    simp only [hω, Finset.sum_const_zero, not_le]
    exact htpos
  rw [measureReal_def, hnull, ENNReal.toReal_zero]
  exact (Real.exp_pos _).le

private lemma bernstein_upper {ι : Type*} [Fintype ι] {M V t : ℝ} [IsProbabilityMeasure P]
    (hM : 0 ≤ M) (ht : 0 ≤ t) {Y : ι → Ω → ℝ} (hY : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (hvar : ∑ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ V) :
    P.real {ω | t ≤ ∑ i, Y i ω} ≤ Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) := by
  let e := (Fintype.equivFin ι).symm
  have hsum : ∀ ω, ∑ j, Y (e j) ω = ∑ i, Y i ω := fun ω => e.sum_comp (fun i => Y i ω)
  have h := bernstein_upper_fin (Y := fun j => Y (e j)) hM ht (hY.precomp e.injective)
    (fun j => hYm (e j)) (fun j => hmean (e j)) (fun j => hbdd (e j))
    ((e.sum_comp (fun i => ∫ ω, (Y i ω) ^ 2 ∂P)).trans_le hvar)
  simpa only [hsum] using h

private lemma bernstein_two_sided {ι : Type*} [Fintype ι] {M V t : ℝ} [IsProbabilityMeasure P]
    (hM : 0 ≤ M) (ht : 0 ≤ t) {Y : ι → Ω → ℝ} (hY : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (hvar : ∑ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ V) :
    P.real {ω | t ≤ |∑ i, Y i ω|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) := by
  let e := (Fintype.equivFin ι).symm
  have hsum : ∀ ω, ∑ j, Y (e j) ω = ∑ i, Y i ω := fun ω => e.sum_comp (fun i => Y i ω)
  have h := bernstein_inequality (X := fun j => Y (e j)) hM ht (hY.precomp e.injective)
    (fun j => hYm (e j)) (fun j => hmean (e j)) (fun j => hbdd (e j))
    ((e.sum_comp (fun i => ∫ ω, (Y i ω) ^ 2 ∂P)).trans_le hvar)
  simp only [hsum] at h
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-! ### One `{0, 1}`-valued summand -/

section Summand

variable [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ}

private lemma integrable_of_zero_or_one (hXm : Measurable X)
    (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) : Integrable X P :=
  Integrable.of_bound hXm.aestronglyMeasurable 1
    (hX01.mono fun ω h => by rcases h with h | h <;> simp [h])

omit [IsProbabilityMeasure P] in
private lemma integral_nonneg_of_zero_or_one (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) :
    0 ≤ ∫ ω, X ω ∂P :=
  integral_nonneg_of_ae (hX01.mono fun ω h => by rcases h with h | h <;> simp [h])

private lemma integral_le_one_of_zero_or_one (hXm : Measurable X)
    (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) : ∫ ω, X ω ∂P ≤ 1 := by
  calc ∫ ω, X ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
        integral_mono_ae (integrable_of_zero_or_one hXm hX01) (integrable_const 1)
          (hX01.mono fun ω h => by rcases h with h | h <;> simp [h])
    _ = 1 := by simp

private lemma abs_centered_le (hc : 0 ≤ c) (hXm : Measurable X)
    (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) :
    ∀ᵐ ω ∂P, |c * X ω - c * ∫ ω, X ω ∂P| ≤ c := by
  have hm0 := integral_nonneg_of_zero_or_one hX01
  have hm1 := integral_le_one_of_zero_or_one hXm hX01
  have h1 : 0 ≤ c * ∫ ω, X ω ∂P := mul_nonneg hc hm0
  have h2 : 0 ≤ c * (1 - ∫ ω, X ω ∂P) := mul_nonneg hc (sub_nonneg.mpr hm1)
  filter_upwards [hX01] with ω h
  rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> nlinarith

private lemma integral_centered_sq_le (hXm : Measurable X)
    (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) :
    ∫ ω, (c * X ω - c * ∫ ω, X ω ∂P) ^ 2 ∂P ≤ c * (c * ∫ ω, X ω ∂P) := by
  set m := ∫ ω, X ω ∂P with hm
  have hpt : ∀ᵐ ω ∂P, (c * X ω - c * m) ^ 2 = c ^ 2 * (1 - 2 * m) * X ω + c ^ 2 * m ^ 2 := by
    filter_upwards [hX01] with ω h
    rcases h with h | h <;> rw [h] <;> ring
  rw [integral_congr_ae hpt,
    integral_add ((integrable_of_zero_or_one hXm hX01).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, ← hm]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (c * m)]

private lemma integral_centered (hXm : Measurable X) (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) :
    ∫ ω, (c * X ω - c * ∫ ω, X ω ∂P) ∂P = 0 := by
  rw [integral_sub ((integrable_of_zero_or_one hXm hX01).const_mul _) (integrable_const _),
    integral_const_mul, integral_const]
  simp

end Summand

/-! ### The weighted Chernoff inequality -/

section Main

variable [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {c : ι → ℝ} {C t : ℝ}
  {X : ι → Ω → ℝ}

private lemma integral_weighted_sum (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    ∫ ω, ∑ i, c i * X i ω ∂P = ∑ i, c i * ∫ ω, X i ω ∂P := by
  rw [integral_finsetSum _ fun i _ => (integrable_of_zero_or_one (hXm i) (hX01 i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private lemma sum_centered (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    ∑ i, (c i * X i ω - c i * ∫ ω, X i ω ∂P) =
      ∑ i, c i * X i ω - ∫ ω', ∑ i, c i * X i ω' ∂P := by
  rw [Finset.sum_sub_distrib, integral_weighted_sum hXm hX01]

/-- The centered summands satisfy the hypotheses of Bernstein's inequality with `M = C` and
`V = C * E[∑ c i * X i]`. -/
private lemma centered_facts (hc : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (hX : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    iIndepFun (fun i ω => c i * X i ω - c i * ∫ ω, X i ω ∂P) P ∧
      (∀ i, Measurable fun ω => c i * X i ω - c i * ∫ ω, X i ω ∂P) ∧
      (∀ i, ∫ ω, (c i * X i ω - c i * ∫ ω, X i ω ∂P) ∂P = 0) ∧
      (∀ i, ∀ᵐ ω ∂P, |c i * X i ω - c i * ∫ ω, X i ω ∂P| ≤ C) ∧
      ∑ i, ∫ ω, (c i * X i ω - c i * ∫ ω, X i ω ∂P) ^ 2 ∂P ≤
        C * ∫ ω, ∑ i, c i * X i ω ∂P := by
  refine ⟨hX.comp (fun i x => c i * x - c i * ∫ ω, X i ω ∂P)
      (fun i => (measurable_id.const_mul _).sub_const _),
    fun i => ((hXm i).const_mul _).sub_const _,
    fun i => integral_centered (hXm i) (hX01 i),
    fun i => (abs_centered_le (hc i) (hXm i) (hX01 i)).mono fun ω h => h.trans (hcC i), ?_⟩
  rw [integral_weighted_sum hXm hX01, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (integral_centered_sq_le (hXm i) (hX01 i)).trans ?_
  exact mul_le_mul_of_nonneg_right (hcC i)
    (mul_nonneg (hc i) (integral_nonneg_of_zero_or_one (hX01 i)))

/-- **Weighted Chernoff inequality, upper tail.**
Let $(\Omega, P)$ be a probability space, let $\iota$ be a finite index set, and let
$(X_i)_{i \in \iota}$ be independent measurable real random variables, each taking values
in $\{0, 1\}$ almost surely. Let $C \in \mathbb{R}$, let $c_i \in \mathbb{R}$ satisfy
$0 \le c_i \le C$ for every $i \in \iota$, and put $X = \sum_{i \in \iota} c_i X_i$ and
$\mu = \mathbb{E}X$. Then for every $t \ge 0$,
$$P(X - \mu \ge t) \le \exp\left(-\frac{t^2}{2C(\mu + t/3)}\right),$$
where a fraction with denominator $0$ is read as $0$.

Derived here from Bernstein's inequality with variance proxy $C \mu$. The source (Theorem 4.1
of Kang, Kelly, Kühn, Methuku and Osthus, Ann. of Math. 198 (2023), citing Chung and Lu, Ann.
Comb. 6 (2002)) states only the two-sided bound. -/
theorem weighted_chernoff_upper (hc : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (ht : 0 ≤ t)
    (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    P.real {ω | t ≤ ∑ i, c i * X i ω - ∫ ω', ∑ i, c i * X i ω' ∂P} ≤
      Real.exp (-(t ^ 2 / (2 * C * (∫ ω, ∑ i, c i * X i ω ∂P + t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · calc P.real _ ≤ 1 := measureReal_le_one
      _ = _ := by simp
  by_cases hC : 0 ≤ C
  · obtain ⟨hY, hYm, hmean, hbdd, hvar⟩ := centered_facts hc hcC hX hXm hX01
    have h := bernstein_upper hC ht hY hYm hmean hbdd hvar
    simp only [sum_centered hXm hX01] at h
    convert h using 4
    ring
  · have : IsEmpty ι := ⟨fun i => hC ((hc i).trans (hcC i))⟩
    have hE : {ω | t ≤ ∑ i, c i * X i ω - ∫ ω', ∑ i, c i * X i ω' ∂P} = ∅ := by
      ext ω
      simp [htpos.not_ge]
    rw [hE, measureReal_empty]
    exact (Real.exp_pos _).le

/-- **Weighted Chernoff inequality, lower tail.**
Let $(\Omega, P)$ be a probability space, let $\iota$ be a finite index set, and let
$(X_i)_{i \in \iota}$ be independent measurable real random variables, each taking values
in $\{0, 1\}$ almost surely. Let $C \in \mathbb{R}$, let $c_i \in \mathbb{R}$ satisfy
$0 \le c_i \le C$ for every $i \in \iota$, and put $X = \sum_{i \in \iota} c_i X_i$ and
$\mu = \mathbb{E}X$. Then for every $t \ge 0$,
$$P(\mu - X \ge t) \le \exp\left(-\frac{t^2}{2C(\mu + t/3)}\right),$$
where a fraction with denominator $0$ is read as $0$.

Derived here from Bernstein's inequality with variance proxy $C \mu$. The source (Theorem 4.1
of Kang, Kelly, Kühn, Methuku and Osthus, Ann. of Math. 198 (2023), citing Chung and Lu, Ann.
Comb. 6 (2002)) states only the two-sided bound. -/
theorem weighted_chernoff_lower (hc : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (ht : 0 ≤ t)
    (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    P.real {ω | t ≤ ∫ ω', ∑ i, c i * X i ω' ∂P - ∑ i, c i * X i ω} ≤
      Real.exp (-(t ^ 2 / (2 * C * (∫ ω, ∑ i, c i * X i ω ∂P + t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · calc P.real _ ≤ 1 := measureReal_le_one
      _ = _ := by simp
  by_cases hC : 0 ≤ C
  · obtain ⟨hY, hYm, hmean, hbdd, hvar⟩ := centered_facts hc hcC hX hXm hX01
    have h := bernstein_upper (Y := fun i ω => -(c i * X i ω - c i * ∫ ω, X i ω ∂P)) hC ht
      (hY.comp (fun _ => Neg.neg) (fun _ => measurable_neg)) (fun i => (hYm i).neg)
      (fun i => by rw [integral_neg, hmean i, neg_zero])
      (fun i => by simpa only [abs_neg] using hbdd i)
      (by simpa only [neg_sq] using hvar)
    simp only [neg_sub, Finset.sum_sub_distrib, ← integral_weighted_sum hXm hX01] at h
    convert h using 4
    ring
  · have : IsEmpty ι := ⟨fun i => hC ((hc i).trans (hcC i))⟩
    have hE : {ω | t ≤ ∫ ω', ∑ i, c i * X i ω' ∂P - ∑ i, c i * X i ω} = ∅ := by
      ext ω
      simp [htpos.not_ge]
    rw [hE, measureReal_empty]
    exact (Real.exp_pos _).le

/-- **Weighted Chernoff inequality** (Chung and Lu).
Let $(\Omega, P)$ be a probability space, let $\iota$ be a finite index set, and let
$(X_i)_{i \in \iota}$ be independent measurable real random variables, each taking values
in $\{0, 1\}$ almost surely. Let $C \in \mathbb{R}$, let $c_i \in \mathbb{R}$ satisfy
$0 \le c_i \le C$ for every $i \in \iota$, and put $X = \sum_{i \in \iota} c_i X_i$ and
$\mu = \mathbb{E}X$. Then for every $t \ge 0$,
$$P(|X - \mu| \ge t) \le 2 \exp\left(-\frac{t^2}{2C(\mu + t/3)}\right),$$
where a fraction with denominator $0$ is read as $0$.

Theorem 4.1 of Kang, Kelly, Kühn, Methuku and Osthus assumes $c_i > 0$ and $C = \max_i c_i$;
here $C$ is any upper bound of the weights and every $t \ge 0$ is allowed.

Lemma 2.1 of Chung and Lu bounds the lower tail by $\exp(-t^2/(2\nu))$ and the upper tail by
$\exp(-t^2/(2(\nu + at/3)))$, where $\nu = \sum_i c_i^2 P(X_i = 1)$ and $a = \max_i c_i$; since
$\nu \le C\mu$ and $a \le C$, the bound above follows.

Sources:
- [F. Chung and L. Lu, *Connected components in random graphs with given expected degree sequences*
  (§2, Lemma 2.1, (2.1) and (2.2))][chung2002connected].
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.1)][kang2023efl]. -/
theorem weighted_chernoff (hc : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (ht : 0 ≤ t)
    (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    P.real {ω | t ≤ |∑ i, c i * X i ω - ∫ ω', ∑ i, c i * X i ω' ∂P|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C * (∫ ω, ∑ i, c i * X i ω ∂P + t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · calc P.real _ ≤ 1 := measureReal_le_one
      _ ≤ _ := by norm_num
  by_cases hC : 0 ≤ C
  · obtain ⟨hY, hYm, hmean, hbdd, hvar⟩ := centered_facts hc hcC hX hXm hX01
    have h := bernstein_two_sided hC ht hY hYm hmean hbdd hvar
    simp only [sum_centered hXm hX01] at h
    convert h using 5
    ring
  · have : IsEmpty ι := ⟨fun i => hC ((hc i).trans (hcC i))⟩
    have hE : {ω | t ≤ |∑ i, c i * X i ω - ∫ ω', ∑ i, c i * X i ω' ∂P|} = ∅ := by
      ext ω
      simp [htpos.not_ge]
    rw [hE, measureReal_empty]
    positivity

end Main

/-! ### Random subsets: independent Bernoulli coordinates -/

section Bernoulli

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The weighted Chernoff inequality for the coordinates `k ↦ ω (e k)` of a product of
Bernoulli laws `Ber(a i, False, p i)` on `ι → Prop`. -/
private lemma weighted_chernoff_pi_aux {a : ι → Prop} {p : ι → I} {κ : Type*} [Fintype κ]
    {e : κ → ι} (he : e.Injective) {c : κ → ℝ} {C t : ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcC : ∀ k, c k ≤ C) (ht : 0 ≤ t) :
    (Measure.pi fun i => bernoulliMeasure (a i) False (p i)).real
        {ω | t ≤ |∑ k, c k * (if ω (e k) then 1 else 0) -
          ∑ k, c k * ((p (e k) : ℝ) * (if a (e k) then 1 else 0))|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C *
        (∑ k, c k * ((p (e k) : ℝ) * (if a (e k) then 1 else 0)) + t / 3)))) := by
  set μ := Measure.pi fun i => bernoulliMeasure (a i) False (p i) with hμ
  let b : Prop → ℝ := fun q => if q then 1 else 0
  have hb : Measurable b := Measurable.of_discrete
  let X : κ → (ι → Prop) → ℝ := fun k ω => b (ω (e k))
  have hX : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun i => bernoulliMeasure (a i) False (p i)) (X := fun _ => b)
      (fun _ => hb.aemeasurable)).precomp he
  have hXm : ∀ k, Measurable (X k) := fun k => hb.comp (measurable_pi_apply (e k))
  have hX01 : ∀ k, ∀ᵐ ω ∂μ, X k ω = 0 ∨ X k ω = 1 := fun k => ae_of_all _ fun ω => by
    by_cases h : ω (e k) <;> simp [X, b, h]
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = (p (e k) : ℝ) * (if a (e k) then 1 else 0) := by
    intro k
    change ∫ ω : ι → Prop, b (ω (e k)) ∂μ = _
    rw [integral_comp_eval hb.aestronglyMeasurable, integral_bernoulliMeasure]
    simp [b]
  have hint : ∫ ω, ∑ k, c k * X k ω ∂μ =
      ∑ k, c k * ((p (e k) : ℝ) * (if a (e k) then 1 else 0)) := by
    rw [integral_weighted_sum hXm hX01]
    exact Finset.sum_congr rfl fun k _ => by rw [hmean k]
  have h := weighted_chernoff hc hcC ht hX hXm hX01
  rw [hint] at h
  exact h

/-- **Weighted Chernoff inequality for a random set with independent elements.** Let $\iota$ be
a finite set, let $p_i \in [0, 1]$ for $i \in \iota$, and let $S \subseteq \iota$ be the random set
that contains each $i$ independently with probability $p_i$: $S = \{i : \omega_i\}$, where
$\omega = (\omega_i)_{i \in \iota}$ is drawn from the product of the laws on
$\{\mathrm{true}, \mathrm{false}\}$ with $P(\omega_i = \mathrm{true}) = p_i$. Let
$C \in \mathbb{R}$, let $c_i \in \mathbb{R}$ satisfy $0 \le c_i \le C$ for every $i \in \iota$, and
put $X = \sum_{i \in S} c_i$ and $\mu = \sum_{i \in \iota} c_i p_i$ (the mean of $X$). Then for
every $t \ge 0$,
$$P(|X - \mu| \ge t) \le 2 \exp\left(-\frac{t^2}{2C(\mu + t/3)}\right),$$
where a fraction with denominator $0$ is read as $0$.

This is the weighted Chernoff inequality for indicator summands.

Sources:
- [F. Chung and L. Lu, *Connected components in random graphs with given expected degree sequences*
  (§2, Lemma 2.1, (2.1) and (2.2))][chung2002connected].
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.1)][kang2023efl]. -/
theorem weighted_chernoff_pi_bernoulli {p : ι → I} {c : ι → ℝ} {C t : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (ht : 0 ≤ t) :
    (Measure.pi fun i => bernoulliMeasure True False (p i)).real
        {ω | t ≤ |∑ i, Set.indicator {j | ω j} c i - ∑ i, c i * (p i : ℝ)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C * (∑ i, c i * (p i : ℝ) + t / 3)))) := by
  classical
  have h := weighted_chernoff_pi_aux (a := fun _ => True) (p := p) (e := id)
    Function.injective_id hc hcC ht
  simp only [id_eq, ↓reduceIte, mul_one] at h
  have h1 : ∀ ω : ι → Prop, ∑ i, Set.indicator {j | ω j} c i =
      ∑ k, c k * (if ω k then 1 else 0) := fun ω =>
    Finset.sum_congr rfl fun i _ => by by_cases hi : ω i <;> simp [hi]
  simp only [h1]
  exact h

/-- **Weighted Chernoff inequality for a binomial random subset.** Let $\iota$ be a finite set,
let $u \subseteq \iota$, let $p \in [0, 1]$, and let $S$ be the random subset of $u$ that contains
each element of $u$ independently with probability $p$ and no element outside $u$. Let
$C \in \mathbb{R}$, let $c_i \in \mathbb{R}$ for $i \in \iota$ satisfy $0 \le c_i \le C$ for every
$i \in u$, and put $X = \sum_{i \in u \cap S} c_i$ and $\mu = p \sum_{i \in u} c_i$ (the mean of
$X$). Then for every $t \ge 0$,
$$P(|X - \mu| \ge t) \le 2 \exp\left(-\frac{t^2}{2C(\mu + t/3)}\right),$$
where a fraction with denominator $0$ is read as $0$.

This is the weighted Chernoff inequality for indicator summands.

Sources:
- [F. Chung and L. Lu, *Connected components in random graphs with given expected degree sequences*
  (§2, Lemma 2.1, (2.1) and (2.2))][chung2002connected].
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.1)][kang2023efl]. -/
theorem weighted_chernoff_setBernoulli {ι : Type*} [Finite ι] {u : Finset ι} {p : I}
    {c : ι → ℝ} {C t : ℝ} (hc : ∀ i ∈ u, 0 ≤ c i) (hcC : ∀ i ∈ u, c i ≤ C) (ht : 0 ≤ t) :
    (setBer((u : Set ι), p)).real
        {s | t ≤ |∑ i ∈ u, s.indicator c i - p * ∑ i ∈ u, c i|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C * (p * ∑ i ∈ u, c i + t / 3)))) := by
  classical
  have := Fintype.ofFinite ι
  have h := weighted_chernoff_pi_aux (a := fun i => i ∈ (u : Set ι)) (p := fun _ => p)
    (e := ((↑) : u → ι)) Subtype.val_injective (c := fun k => c k) (fun k => hc k k.2)
    (fun k => hcC k k.2) ht
  simp only [Finset.mem_coe, Finset.coe_mem, ↓reduceIte, mul_one] at h
  have h1 : ∀ ω : ι → Prop, ∑ i ∈ u, Set.indicator {j | ω j} c i =
      ∑ k : u, c k * (if ω k then 1 else 0) := fun ω => by
    rw [← Finset.sum_coe_sort u]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : ω k <;> simp [hk]
  have h2 : (p : ℝ) * ∑ i ∈ u, c i = ∑ k : u, c k * (p : ℝ) := by
    rw [← Finset.sum_coe_sort u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [measureReal_def, setBernoulli_apply', Measure.infinitePi_eq_pi, ← measureReal_def]
  have hpre : (fun q : ι → Prop => {i | q i}) ⁻¹'
      {s : Set ι | t ≤ |∑ i ∈ u, s.indicator c i - p * ∑ i ∈ u, c i|} =
      {ω | t ≤ |∑ k : u, c k * (if ω k then 1 else 0) - ∑ k : u, c k * (p : ℝ)|} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [h1, h2]
  rw [hpre, h2]
  exact h

end Bernoulli

end MathlibExt.Probability.WeightedChernoff
