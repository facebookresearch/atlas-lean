/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DeMoivreLaplace
public import MathlibExt.Probability.Quantile
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.Resampling.BootstrapQuantile

/-!
# The beacon likelihood-ratio test reduces to counting yes answers

A genomic beacon over `N` genomes answers allele-presence queries with yes (`1`) or no (`0`).
An adversary queries the beacon at sites where a target genome carries the alternate allele.
Under `H₀` (the target is not in the beacon) an answer is no with probability `D_N`, the
probability that none of `N` genomes carries the alternate allele; under `H₁` (the target is in
the beacon) it is no with probability `δ D_{N-1}`, where `δ` is the probability that the target's
allele is missing from the beacon copy. The answers are independent across sites.

## Main result

`likelihoodRatioTest_reduces_to_yes_count` states the whole result. The answers are measurable
`{0, 1}`-valued functions `X i` on a measurable space, independent under each of two probability
measures `P₀` (for `H₀`) and `P₁` (for `H₁`), with `P₀ (X i = 0) = D_N` and
`P₁ (X i = 0) = δ D_{N-1}`. Write `Λ_n(x)` for the logarithm of the ratio of the probabilities,
under `P₀` and under `P₁`, that the first `n` answers are `x 0, …, x (n - 1)`, and `S_n` for the
number of yes answers among them.

* For `0 < D_N < 1` and `0 < δ D_{N-1} < 1`, for all `{0, 1}`-valued answers:
  `Λ_n = ∑ᵢ [xᵢ log((1 - D_N) / (1 - δ D_{N-1})) + (1 - xᵢ) log(D_N / (δ D_{N-1}))] = n B + C ∑ᵢ xᵢ`
  with `B = log(D_N / (δ D_{N-1}))` and
  `C = log(δ D_{N-1} (1 - D_N) / (D_N (1 - δ D_{N-1})))`; `C` has the sign of `δ D_{N-1} - D_N`;
  and if `δ D_{N-1} < D_N`, then `C < 0` and `Λ_n < t` exactly when `∑ᵢ xᵢ > (t - n B) / C`.
* For every `D_N`: under `P₀`, `S_n` is binomial with parameters `n` and `1 - D_N`.
* For `0 < α < 1`: the upper `α` quantile of the law of `S_n` under `P₀` is the least threshold
  `t` with `P₀ (S_n > t) ≤ α`. If also `0 < D_N < 1`, then, as `n → ∞`, this quantile is
  `n (1 - D_N) + z_{1-α} √(n D_N (1 - D_N))` up to `o(√n)`, and the test that rejects when
  `S_n > n (1 - D_N) + z_{1-α} √(n D_N (1 - D_N))` has level tending to `α`; here `z_{1-α}` is
  the `(1 - α)`-quantile of the standard normal law. Both limits come from the De Moivre–Laplace
  theorem `ProbabilityTheory.deMoivreLaplace_tendstoInDistribution`.

## References

* S. S. Shringarpure and C. D. Bustamante, *Privacy risks from genomic data-sharing beacons*,
  Am. J. Hum. Genet. 97 (2015), 631–646, LRT section and Appendix A (the likelihoods, the
  statistic `n B + C ∑ xᵢ`, `C < 0` for `δ < D_N / D_{N-1}`, and the binomial null law).
* M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, *Aftermath of Bustamante attack on
  genomic beacon service*, BMC Med. Genomics 10 (Suppl. 2) (2017), 43, Eqs. (1)–(4) and (6) (the
  threshold `(t_α - n B) / C` for the count, and its normal approximation with `z_{0.95} ≈ 1.65`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Domains.Biology.StatisticalGenetics.BeaconMembership

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The likelihood of the observed answers -/

-- The probability that a `{0, 1}`-valued answer takes the value `y ∈ {0, 1}`.
private lemma measureReal_preimage_singleton {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) {q : ℝ}
    (hq : P.real {ω | Y ω = 0} = q) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    P.real (Y ⁻¹' {y}) = if y = 0 then q else 1 - q := by
  have hm : MeasurableSet {ω | Y ω = 0} := hY (measurableSet_singleton 0)
  rcases hy with rfl | rfl
  · simp only [↓reduceIte]
    exact hq
  · have hcompl : Y ⁻¹' {1} = {ω | Y ω = 0}ᶜ := by
      ext ω
      rcases h01 ω with h | h <;> simp [h]
    simp only [one_ne_zero, ↓reduceIte]
    rw [hcompl, probReal_compl_eq_one_sub hm, hq]

-- Under independence, the probability that the first `n` answers are `x` is the product of the
-- probabilities of the single answers.
private lemma measureReal_answers_eq_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hind : iIndepFun X P) {q : ℝ} (hq : ∀ i, P.real {ω | X i ω = 0} = q) (n : ℕ)
    {x : ℕ → ℝ} (hx : ∀ i < n, x i = 0 ∨ x i = 1) :
    P.real {ω | ∀ i < n, X i ω = x i} =
      ∏ i ∈ Finset.range n, if x i = 0 then q else 1 - q := by
  have hset : {ω | ∀ i < n, X i ω = x i} = ⋂ i ∈ Finset.range n, X i ⁻¹' {x i} := by
    ext ω
    simp
  rw [hset, measureReal_def,
    hind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun i => {x i})
      (fun i _ => measurableSet_singleton _), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← measureReal_def]
  exact measureReal_preimage_singleton (hX i) (h01 i) (hq i) (hx i (Finset.mem_range.mp hi))

-- The logarithm of the likelihood ratio of `{0, 1}`-valued answers.
private lemma log_prod_div_prod {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i = 0 ∨ x i = 1)
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀ ∧ q₀ < 1) (hq₁ : 0 < q₁ ∧ q₁ < 1) :
    Real.log ((∏ i ∈ Finset.range n, if x i = 0 then q₀ else 1 - q₀) /
        ∏ i ∈ Finset.range n, if x i = 0 then q₁ else 1 - q₁) =
      ∑ i ∈ Finset.range n,
        (x i * Real.log ((1 - q₀) / (1 - q₁)) + (1 - x i) * Real.log (q₀ / q₁)) := by
  have h₀ : (1 - q₀) / (1 - q₁) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have h₁ : q₀ / q₁ ≠ 0 := (div_pos hq₀.1 hq₁.1).ne'
  rw [← Finset.prod_div_distrib, Real.log_prod]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rcases hx i (Finset.mem_range.mp hi) with h | h <;> simp [h]
  · intro i hi
    rcases hx i (Finset.mem_range.mp hi) with h | h <;> simp [h, h₀, h₁]

-- The sum is affine in the number of yes answers.
private lemma sum_eq_affine (n : ℕ) (x : ℕ → ℝ) (a b : ℝ) :
    ∑ i ∈ Finset.range n, (x i * a + (1 - x i) * b) =
      n * b + (a - b) * ∑ i ∈ Finset.range n, x i := by
  have h : ∀ i ∈ Finset.range n, x i * a + (1 - x i) * b = b + (a - b) * x i :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.mul_sum]

-- The coefficient of the number of yes answers.
private lemma log_div_sub_log_div {q₀ q₁ : ℝ} (hq₀ : 0 < q₀ ∧ q₀ < 1) (hq₁ : 0 < q₁ ∧ q₁ < 1) :
    Real.log ((1 - q₀) / (1 - q₁)) - Real.log (q₀ / q₁) =
      Real.log (q₁ * (1 - q₀) / (q₀ * (1 - q₁))) := by
  have h₀ : q₀ ≠ 0 := hq₀.1.ne'
  have h₁ : q₁ ≠ 0 := hq₁.1.ne'
  have h₀' : 1 - q₀ ≠ 0 := (sub_pos.mpr hq₀.2).ne'
  have h₁' : 1 - q₁ ≠ 0 := (sub_pos.mpr hq₁.2).ne'
  rw [← Real.log_div (div_ne_zero h₀' h₁') (div_ne_zero h₀ h₁)]
  congr 1
  field_simp

-- The sign of the coefficient `C`.
private lemma sign_log_ratio {q₀ q₁ : ℝ} (hq₀ : 0 < q₀ ∧ q₀ < 1) (hq₁ : 0 < q₁ ∧ q₁ < 1) :
    SignType.sign (Real.log (q₁ * (1 - q₀) / (q₀ * (1 - q₁)))) = SignType.sign (q₁ - q₀) := by
  have hden : 0 < q₀ * (1 - q₁) := mul_pos hq₀.1 (sub_pos.mpr hq₁.2)
  have hnum : 0 < q₁ * (1 - q₀) := mul_pos hq₁.1 (sub_pos.mpr hq₀.2)
  have hr : 0 < q₁ * (1 - q₀) / (q₀ * (1 - q₁)) := div_pos hnum hden
  rcases lt_trichotomy q₁ q₀ with h | h | h
  · rw [sign_neg (sub_neg.mpr h),
      sign_neg ((Real.log_neg_iff hr).mpr ((div_lt_one hden).mpr (by nlinarith)))]
  · subst h
    rw [sub_self, sign_zero, div_self hden.ne', Real.log_one, sign_zero]
  · rw [sign_pos (sub_pos.mpr h),
      sign_pos ((Real.log_pos_iff hr.le).mpr ((one_lt_div hden).mpr (by nlinarith)))]

/-! ### The binomial law of the number of yes answers -/

-- Under `H₀` the number of yes answers among the first `n` is binomial.
private lemma measureReal_sum_eq_nat {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hind : iIndepFun X P) {q : ℝ} (hq : ∀ i, P.real {ω | X i ω = 0} = q) (n k : ℕ) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} = n.choose k * (1 - q) ^ k * q ^ (n - k) := by
  classical
  let E : Fin n → Set Ω := fun i => X i ⁻¹' {1}
  have hEm : ∀ i, MeasurableSet (E i) := fun i => hX i (measurableSet_singleton 1)
  have hindE : iIndepSet E P := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro s
    exact (hind.precomp Fin.val_injective).measure_inter_preimage_eq_mul s
      (sets := fun _ => {1}) (fun _ _ => measurableSet_singleton 1)
  have hpE : ∀ i, P.real (E i) = 1 - q := fun i => by
    simpa using measureReal_preimage_singleton (hX i) (h01 i) (hq i) (Or.inr rfl)
  have hcount := hindE.measureReal_ncard_eq hEm hpE k
  rw [sub_sub_cancel] at hcount
  rw [← hcount]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hsum : ∑ i ∈ Finset.range n, X i ω = (({i | ω ∈ E i} : Set (Fin n)).ncard : ℝ) := by
    rw [Finset.sum_range, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 i ω with h | h <;> simp [E, h]
  rw [hsum, Nat.cast_inj]

/-! ### The normal approximation of the threshold -/

-- The De Moivre–Laplace theorem for the answers under `H₀`.
private lemma tendstoInDistribution_standardized {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hind : iIndepFun X P) {q : ℝ} (hq : ∀ i, P.real {ω | X i ω = 0} = q)
    (hq01 : 0 < q ∧ q < 1) :
    TendstoInDistribution (fun n ω => deMoivreLaplaceStandardized X (1 - q) n ω) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hE : ∀ i, X i = (X i ⁻¹' {1}).indicator 1 := fun i => by
    funext ω
    rcases h01 i ω with h | h <;> simp [h]
  have hp1 : ∀ i, P.real (X i ⁻¹' {1}) = 1 - q := fun i => by
    simpa using measureReal_preimage_singleton (hX i) (h01 i) (hq i) (Or.inr rfl)
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 1 - q := fun i => by
    have h := integral_indicator_one (μ := P) (hX i (measurableSet_singleton 1))
    rw [← hE i, hp1 i] at h
    exact h
  have hmap : ∀ i, P.map (X i) = P.map (X 0) := fun i => by
    have hi := (hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := P)
      (hX i (measurableSet_singleton 1)).nullMeasurableSet).map_eq
    have h0 := (hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := P)
      (hX 0 (measurableSet_singleton 1)).nullMeasurableSet).map_eq
    rw [← hE i] at hi
    rw [← hE 0] at h0
    rw [hi, h0]
    simp only [hp1]
  exact deMoivreLaplace_tendstoInDistribution X (by linarith [hq01.2]) (by linarith [hq01.1])
    (fun i => Eventually.of_forall (h01 i)) hmean hind
    (fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable, hmap i⟩)

-- The quantile function commutes with an increasing affine change of variable.
private lemma cdfQuantile_map_sub_div (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {s : ℝ}
    (hs : 0 < s) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdfQuantile (μ.map fun x => (x - a) / s) u = (cdfQuantile μ u - a) / s := by
  have hf : Measurable fun x : ℝ => (x - a) / s := by fun_prop
  have hcdf : ∀ y, cdf (μ.map fun x => (x - a) / s) y = cdf μ (a + s * y) := fun y => by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [div_le_iff₀ hs]
    constructor <;> intro h <;> linarith
  have key : ∀ y, cdfQuantile (μ.map fun x => (x - a) / s) u ≤ y ↔
      (cdfQuantile μ u - a) / s ≤ y := fun y => by
    rw [cdfQuantile_le_iff _ hu, hcdf, ← cdfQuantile_le_iff _ hu, div_le_iff₀ hs]
    constructor <;> intro h <;> linarith
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

-- The upper `α` quantile of the law of a statistic is the least threshold of level `α`.
private lemma cdfQuantile_least_threshold {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS : Measurable S) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    P.real {ω | cdfQuantile (P.map S) (1 - α) < S ω} ≤ α ∧
      ∀ t < cdfQuantile (P.map S) (1 - α), α < P.real {ω | t < S ω} := by
  have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hgt : ∀ t, P.real {ω | t < S ω} = 1 - cdf (P.map S) t := fun t => by
    have hset : {ω | t < S ω} = (S ⁻¹' Set.Iic t)ᶜ := by
      ext ω
      simp
    rw [cdf_eq_real, map_measureReal_apply hS measurableSet_Iic, hset,
      probReal_compl_eq_one_sub (hS measurableSet_Iic)]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hgt]
    linarith [cdfQuantile_mem (P.map S) hu]
  · rw [hgt]
    have hlt : cdf (P.map S) t < 1 - α := by
      by_contra h
      exact (not_le.mpr ht) ((cdfQuantile_le_iff _ hu).mpr (not_lt.mp h))
    linarith

-- The upper tail of the standardized sums tends to the standard normal upper tail.
private lemma tendsto_measureReal_lt_standardized {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {p : ℝ}
    (hdist : TendstoInDistribution (fun n ω => deMoivreLaplaceStandardized X p n ω) atTop id
      (fun _ => P) (gaussianReal 0 1)) (z : ℝ) :
    Tendsto (fun n : ℕ => P.real {ω | z < deMoivreLaplaceStandardized X p n ω}) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) z)) := by
  have hlim := by simpa [Measure.map_id] using hdist.tendsto
  have hnull : ((⟨gaussianReal 0 (1 : NNReal), inferInstance⟩ : ProbabilityMeasure ℝ)
      : Measure ℝ) (frontier (Set.Ioi z)) = 0 := by
    have hns : NullSingletonClass (gaussianReal 0 (1 : NNReal)) :=
      nullSingletonClass_gaussianReal (by norm_num)
    change (gaussianReal 0 (1 : NNReal)) (frontier (Set.Ioi z)) = 0
    rw [frontier_Ioi]
    exact measure_singleton z
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hnull
  have hport' : Tendsto
      (fun n => (P.map (fun ω => deMoivreLaplaceStandardized X p n ω)) (Set.Ioi z))
      atTop (𝓝 ((gaussianReal 0 1) (Set.Ioi z))) :=
    hport
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport'
  have hterm : ∀ n : ℕ, P.real {ω | z < deMoivreLaplaceStandardized X p n ω}
      = ((P.map (fun ω => deMoivreLaplaceStandardized X p n ω)) (Set.Ioi z)).toReal := by
    intro n
    rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) measurableSet_Ioi]
    rfl
  have hlimval : ((gaussianReal 0 1) (Set.Ioi z)).toReal = 1 - cdf (gaussianReal 0 1) z := by
    rw [cdf_eq_real, ← measureReal_def, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
  simp_rw [hterm]
  rw [← hlimval]
  exact hreal

/-! ### The main result -/

/-- **Beacon likelihood-ratio test reduces to counting yes answers.** A genomic beacon over $N$
genomes is queried at sites where a target genome carries the alternate allele. The answers are
measurable functions $X_0, X_1, \dots$ on $\Omega$ with values in $\{0, 1\}$ (yes $= 1$,
no $= 0$). Under $H_0$ (the target is not in the beacon) they are independent for a probability
measure $P_0$, with $P_0(X_i = 0) = D_N$ for every $i$; under $H_1$ (the target is in the
beacon) they are independent for a probability measure $P_1$, with
$P_1(X_i = 0) = \delta D_{N-1}$ for every $i$. Here $D_m$ stands for the probability that none of
$m$ genomes carries the alternate allele and $\delta$ for the probability that the target's
allele is missing from the beacon copy; the statement uses only the real numbers $D_N$,
$D_{N-1}$ (with $N - 1$ the truncated difference) and $\delta$. For a real sequence $x$ let
$\Lambda_n(x) = \log\bigl(P_0(X_i = x_i \text{ for all } i < n) /
P_1(X_i = x_i \text{ for all } i < n)\bigr)$, the log-likelihood ratio of the answers
$x_0, \dots, x_{n-1}$; let $B = \log\bigl(D_N / (\delta D_{N-1})\bigr)$,
$C = \log\bigl(\delta D_{N-1} (1 - D_N) / (D_N (1 - \delta D_{N-1}))\bigr)$ and
$S_n = X_0 + \dots + X_{n-1}$, the number of yes answers among the first $n$. Then:

1. If $0 < D_N < 1$ and $0 < \delta D_{N-1} < 1$, then for every $n$ and every $x$ with
   $x_i \in \{0, 1\}$ for $i < n$,
   $\Lambda_n(x) = \sum_{i < n} \bigl[x_i \log\bigl((1 - D_N) / (1 - \delta D_{N-1})\bigr) +
   (1 - x_i) \log\bigl(D_N / (\delta D_{N-1})\bigr)\bigr] = n B + C \sum_{i < n} x_i$.
   The sign of $C$ is the sign of $\delta D_{N-1} - D_N$. If $\delta D_{N-1} < D_N$, then
   $C < 0$, and for every such $x$ and every real $t$, $\Lambda_n(x) < t$ if and only if
   $\sum_{i < n} x_i > (t - n B) / C$.
2. For all $n, k \in \mathbb{N}$, $P_0(S_n = k) = \binom{n}{k} (1 - D_N)^k D_N^{n - k}$, which is
   $0$ for $k > n$ (as $\binom{n}{k} = 0$, the exponent $n - k$ being truncated at $0$): under
   $H_0$, $S_n$ has the binomial law with parameters $n$ and $1 - D_N$.
3. Let $0 < \alpha < 1$, and let $t'_\alpha(n) = \inf \{t : P_0(S_n \le t) \ge 1 - \alpha\}$ be
   the upper $\alpha$ quantile of the law of $S_n$ under $P_0$. Then
   $P_0(S_n > t'_\alpha(n)) \le \alpha$, and $P_0(S_n > t) > \alpha$ for every
   $t < t'_\alpha(n)$. If moreover $0 < D_N < 1$, and $z_{1 - \alpha} = \Phi^{-1}(1 - \alpha)$
   is the $(1 - \alpha)$-quantile of the standard normal distribution, then, as $n \to \infty$,
   $(t'_\alpha(n) - n (1 - D_N)) / \sqrt{n D_N (1 - D_N)} \to z_{1 - \alpha}$ and
   $P_0\bigl(S_n > n (1 - D_N) + z_{1 - \alpha} \sqrt{n D_N (1 - D_N)}\bigr) \to \alpha$.

S. S. Shringarpure and C. D. Bustamante, Am. J. Hum. Genet. 97 (2015), LRT section and
Appendix A; M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, BMC Med. Genomics 10
(Suppl. 2) (2017), Eqs. (1)–(4) and (6). -/
theorem likelihoodRatioTest_reduces_to_yes_count {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {D : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hind₀ : iIndepFun X P₀) (hH₀ : ∀ i, P₀.real {ω | X i ω = 0} = D N)
    (hind₁ : iIndepFun X P₁) (hH₁ : ∀ i, P₁.real {ω | X i ω = 0} = δ * D (N - 1)) :
    let Λ : ℕ → (ℕ → ℝ) → ℝ := fun n x =>
      Real.log (P₀.real {ω | ∀ i < n, X i ω = x i} / P₁.real {ω | ∀ i < n, X i ω = x i})
    let B := Real.log (D N / (δ * D (N - 1)))
    let C := Real.log (δ * D (N - 1) * (1 - D N) / (D N * (1 - δ * D (N - 1))))
    let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, X i ω
    ((0 < D N ∧ D N < 1) → (0 < δ * D (N - 1) ∧ δ * D (N - 1) < 1) →
      (∀ (n : ℕ) (x : ℕ → ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
        Λ n x = ∑ i ∈ Finset.range n, (x i * Real.log ((1 - D N) / (1 - δ * D (N - 1))) +
            (1 - x i) * Real.log (D N / (δ * D (N - 1)))) ∧
          Λ n x = n * B + C * ∑ i ∈ Finset.range n, x i) ∧
      SignType.sign C = SignType.sign (δ * D (N - 1) - D N) ∧
      (δ * D (N - 1) < D N → C < 0 ∧
        ∀ (n : ℕ) (x : ℕ → ℝ) (t : ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
          (Λ n x < t ↔ (t - n * B) / C < ∑ i ∈ Finset.range n, x i))) ∧
    (∀ n k : ℕ, P₀.real {ω | S n ω = k} = n.choose k * (1 - D N) ^ k * D N ^ (n - k)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let z := cdfQuantile (gaussianReal 0 1) (1 - α)
      let t' : ℕ → ℝ := fun n => cdfQuantile (P₀.map (S n)) (1 - α)
      (∀ n : ℕ, P₀.real {ω | t' n < S n ω} ≤ α ∧ ∀ t < t' n, α < P₀.real {ω | t < S n ω}) ∧
      ((0 < D N ∧ D N < 1) →
        Tendsto (fun n : ℕ => (t' n - n * (1 - D N)) / Real.sqrt (n * D N * (1 - D N))) atTop
          (𝓝 z) ∧
        Tendsto (fun n : ℕ =>
            P₀.real {ω | n * (1 - D N) + z * Real.sqrt (n * D N * (1 - D N)) < S n ω}) atTop
          (𝓝 α))) := by
  intro Λ B C S
  have hS : ∀ n, Measurable (S n) := fun n => Finset.measurable_sum _ fun i _ => hX i
  refine ⟨fun hD hδD => ?_, fun n k => measureReal_sum_eq_nat hX h01 hind₀ hH₀ n k,
    fun α hα0 hα1 => ?_⟩
  · -- the likelihood ratio, its affine form and the count test
    have hΛ : ∀ (n : ℕ) (x : ℕ → ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
        Λ n x = ∑ i ∈ Finset.range n, (x i * Real.log ((1 - D N) / (1 - δ * D (N - 1))) +
            (1 - x i) * Real.log (D N / (δ * D (N - 1)))) := fun n x hx => by
      simp only [Λ]
      rw [measureReal_answers_eq_prod hX h01 hind₀ hH₀ n hx,
        measureReal_answers_eq_prod hX h01 hind₁ hH₁ n hx]
      exact log_prod_div_prod hx hD hδD
    have hΛaff : ∀ (n : ℕ) (x : ℕ → ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
        Λ n x = n * B + C * ∑ i ∈ Finset.range n, x i := fun n x hx => by
      rw [hΛ n x hx, sum_eq_affine, log_div_sub_log_div hD hδD]
    refine ⟨fun n x hx => ⟨hΛ n x hx, hΛaff n x hx⟩, sign_log_ratio hD hδD, fun hlt => ?_⟩
    have hC : C < 0 := by
      have h := sign_log_ratio hD hδD
      rw [sign_neg (sub_neg.mpr hlt)] at h
      exact sign_eq_neg_one_iff.mp h
    refine ⟨hC, fun n x t hx => ?_⟩
    rw [hΛaff n x hx, div_lt_iff_of_neg hC]
    constructor <;> intro h <;> linarith [mul_comm (∑ i ∈ Finset.range n, x i) C]
  · -- the threshold
    intro z t'
    refine ⟨fun n => cdfQuantile_least_threshold (hS n) ⟨hα0, hα1⟩, fun hD => ?_⟩
    have hdist := tendstoInDistribution_standardized hX h01 hind₀ hH₀ hD
    have hσ : ∀ n : ℕ, 0 < n → 0 < Real.sqrt (n * D N * (1 - D N)) := fun n hn =>
      Real.sqrt_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hD.1) (sub_pos.mpr hD.2))
    have hZ : ∀ (n : ℕ) (ω : Ω), deMoivreLaplaceStandardized X (1 - D N) n ω =
        (S n ω - n * (1 - D N)) / Real.sqrt (n * D N * (1 - D N)) := fun n ω => by
      simp only [deMoivreLaplaceStandardized, S]
      congr 2
      ring
    have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    constructor
    · -- the exact threshold, standardized, tends to `z`
      have hq := tendsto_cdfQuantile_of_tendstoInDistribution hdist
        (F := cdf (gaussianReal 0 1)) (fun x => by rw [Measure.map_id, cdf_eq_real])
        (continuous_cdf_gaussianReal 0 one_ne_zero) (strictMono_cdf_gaussianReal 0 one_ne_zero)
        hu
      rw [Measure.map_id] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hmap : P₀.map (fun ω => deMoivreLaplaceStandardized X (1 - D N) n ω) =
          (P₀.map (S n)).map fun y => (y - n * (1 - D N)) / Real.sqrt (n * D N * (1 - D N)) := by
        rw [Measure.map_map (by fun_prop) (hS n)]
        congr 1
        funext ω
        exact hZ n ω
      rw [hmap, cdfQuantile_map_sub_div _ _ (hσ n hn) hu]
    · -- the level of the test with the normal threshold tends to `α`
      have hcdfz : cdf (gaussianReal 0 1) z = 1 - α :=
        cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu
      have hlev := tendsto_measureReal_lt_standardized hdist z
      rw [hcdfz, sub_sub_cancel] at hlev
      refine hlev.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, hZ n ω]
      rw [lt_div_iff₀ (hσ n hn)]
      constructor <;> intro h <;> linarith

end Domains.Biology.StatisticalGenetics.BeaconMembership
