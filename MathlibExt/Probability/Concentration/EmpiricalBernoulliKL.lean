/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import MathlibExt.Probability.BernoulliSumPmf
import Mathlib.Tactic

/-!
# Seeger's exponential moment for the empirical Bernoulli divergence

Under a nondegenerate parameter the exponential weight changes the mass of each count to
its binomial mass at the empirical parameter. At the two degenerate parameters this identity
need not hold on impossible counts; the sample then has divergence zero almost surely.
-/

open MeasureTheory Set Finset Real
open scoped ENNReal NNReal
open InformationTheory (binaryRelativeEntropy binaryRelativeEntropyTerm)

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- **Empirical Bernoulli mean.** For $n>0$ binary observations the empirical parameter is the
number of successes divided by $n$, including zero and one if all observations agree.

Source: Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process Classification*,
[Appendix A, p. 264](https://www.jmlr.org/papers/volume3/seeger02a/seeger02a.pdf#page=32),
for the empirical mean of binary losses. -/
@[expose] public noncomputable def empiricalBernoulliMean (hn : 0 < n) (v : Fin n → Bool) :
    unitInterval := ⟨(∑ i, (v i).toNat : ℕ) / (n : ℝ), by
  have h : (∑ i, (v i).toNat) ≤ n := calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ ↦ by cases v i <;> decide)
    _ = _ := by simp
  exact ⟨by positivity, (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast h)⟩⟩

private noncomputable def frac (n k : ℕ) : unitInterval := projIcc 0 1 (by norm_num) (k / (n : ℝ))

private lemma frac_val (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : (frac n k : ℝ) = k / (n : ℝ) := by
  have h : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)⟩
  simp [frac, projIcc_of_mem _ h]

private lemma count_law [IsProbabilityMeasure P] (X : Fin n → Ω → Bool) (p : unitInterval)
    (hi : iIndepFun X P) (hx : ∀ i, HasLaw (X i) (bernoulliMeasure true false p) P) :
    HasLaw (fun ω ↦ ∑ i, (X i ω).toNat) (binomial n p) P := by
  let Y (i : Fin n) := (hx i).aemeasurable.mk (X i)
  have hm (i) : Measurable (Y i) := (hx i).aemeasurable.measurable_mk
  have he (i) : X i =ᵐ[P] Y i := (hx i).aemeasurable.ae_eq_mk
  have hnat : Measurable Bool.toNat := measurable_of_finite _
  let Z (i : Fin n) := Bool.toNat ∘ Y i
  have hb (i) : IsBernoulliRV (Z i) P p := by
    refine ⟨p.2, ?_⟩
    have hl : HasLaw Bool.toNat (bernoulliMeasure (1 : ℕ) 0 p) (bernoulliMeasure true false p) :=
      ⟨hnat.aemeasurable, map_bernoulliMeasure true false Bool.toNat p⟩
    exact hl.comp ((hx i).congr (he i).symm)
  have hz (i) : Measurable (Z i) := hnat.comp (hm i)
  have hi' := (hi.congr he).comp (fun _ ↦ Bool.toNat) (fun _ ↦ hnat)
  have hs : Measurable (fun ω ↦ ∑ i, Z i ω) := Finset.measurable_fun_sum _ fun i _ ↦ hz i
  have hsum : HasLaw (fun ω ↦ ∑ i, Z i ω) (binomial n p) P := by
    refine ⟨hs.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [Measure.map_apply hs (measurableSet_singleton k), binomial_singleton,
      ← bernoulli_sum_pmf_iid hb hi' hz k, ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply hsum.congr
  filter_upwards [ae_all_iff.2 he] with ω hω
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Bool.toNat (hω i)

private lemma kl_term {a b : ℝ} (hb : b ≠ 0) :
    binaryRelativeEntropyTerm a b = (a * log (a / b) : ℝ) := by
  by_cases ha : a = 0 <;> simp [binaryRelativeEntropyTerm, ha, hb]

private lemma exp_count_log {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a = 0 → k = 0) :
    exp ((k : ℝ) * log (a / b)) = (a / b) ^ k := by
  by_cases haz : a = 0
  · simp [h haz]
  · rw [exp_nat_mul, exp_log (div_pos (lt_of_le_of_ne ha (Ne.symm haz)) hb)]

private lemma weighted_atom (hn : 0 < n) {k : ℕ} (hk : k ≤ n) {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    binomial n p {k} * EReal.exp (n * binaryRelativeEntropy (frac n k) p) =
      binomial n (frac n k) {k} := by
  let q := frac n k
  have hq : (q : ℝ) = k / (n : ℝ) := frac_val hn hk
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqk : (n : ℝ) * q = k := by rw [hq]; field_simp
  have hqj : (n : ℝ) * (1 - (q : ℝ)) = (n - k : ℕ) := by rw [Nat.cast_sub hk]; linarith
  have hdiv : binaryRelativeEntropy q p =
      (((q : ℝ) * log (q / (p : ℝ)) +
        (1 - (q : ℝ)) * log ((1 - (q : ℝ)) / (1 - (p : ℝ)))) : ℝ) := by
    rw [binaryRelativeEntropy, kl_term h0.ne', kl_term (sub_pos.2 h1).ne', EReal.coe_add]
  change binomial n p {k} * EReal.exp (n * binaryRelativeEntropy q p) = binomial n q {k}
  rw [hdiv, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  have hex : exp ((n : ℝ) * ((q : ℝ) * log (q / (p : ℝ)) +
      (1 - (q : ℝ)) * log ((1 - (q : ℝ)) / (1 - (p : ℝ))))) =
      ((q : ℝ) / p) ^ k * ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (n - k) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hqk, hqj, exp_add]
    rw [exp_count_log q.2.1 h0 (fun hh ↦ by rw [hh, mul_zero] at hqk; exact_mod_cast hqk.symm),
      exp_count_log (sub_nonneg.2 q.2.2) (sub_pos.2 h1) (fun hh ↦ by
        rw [hh, mul_zero] at hqj; exact_mod_cast hqj.symm)]
  rw [hex, binomial_singleton, binomial_singleton,
    ← ENNReal.ofReal_mul (binomial_nonneg (n := n) (p := p) (k := k))]
  congr 1
  rw [div_pow, div_pow]; field_simp [h0.ne', (sub_pos.2 h1).ne']

private lemma binomial_end (n : ℕ) : binomial n 0 = Measure.dirac 0 ∧
    binomial n 1 = Measure.dirac n := by
  constructor <;> apply Measure.ext_of_singleton <;> intro k <;> rw [binomial_singleton]
  · by_cases h : k = 0 <;> simp [h, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · by_cases h : k = n
    · subst k; simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [Nat.sub_ne_zero_of_lt hlt, Measure.dirac_apply' _ (measurableSet_singleton _),
          Ne.symm h]
      · simp [Nat.choose_eq_zero_of_lt hgt, Measure.dirac_apply' _ (measurableSet_singleton _),
          Ne.symm h]

/-- **Exponential moment of the empirical Bernoulli relative entropy.** For $n\ge1$ independent
Bernoulli observations of common parameter $p$, write $\hat p$ for their empirical mean. Then
$E[\exp(n\,\mathrm{kl}(\hat p\Vert p))]\le n+1$. For $0<p<1$ the expectation is exactly
$\sum_{k=0}^n\binom nk(k/n)^k(1-k/n)^{n-k}$, independent of $p$; for $p=0$ or $p=1$ it is
one. The divergence is in nats and may be infinite on outcomes of probability zero.

Source: Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process Classification*,
[Appendix A, computation before (21), p. 264](https://www.jmlr.org/papers/volume3/seeger02a/seeger02a.pdf#page=32),
for the binomial sum and the bound. The degenerate parameters $p=0$ and $p=1$ are not covered by
the source and are proved here. -/
public theorem bernoulli_empirical_kl_exp_moment [IsProbabilityMeasure P] (hn : 0 < n)
    {X : Fin n → Ω → Bool} {p : unitInterval} (hi : iIndepFun X P)
    (hx : ∀ i, HasLaw (X i) (bernoulliMeasure true false p) P) :
    let M := ∫⁻ ω, EReal.exp (n * binaryRelativeEntropy (empiricalBernoulliMean hn (X · ω)) p) ∂P
    M ≤ n + 1 ∧
      (0 < (p : ℝ) → (p : ℝ) < 1 → M = ∑ k ∈ Finset.Iic n, ENNReal.ofReal
        ((n.choose k : ℝ) * (k / (n : ℝ)) ^ k * (1 - k / (n : ℝ)) ^ (n - k))) ∧
      (p = 0 ∨ p = 1 → M = 1) := by
  intro M
  let F (k : ℕ) := EReal.exp (n * binaryRelativeEntropy (frac n k) p)
  have hmean (v : Fin n → Bool) : empiricalBernoulliMean hn v = frac n (∑ i, (v i).toNat) := by
    apply Subtype.ext; symm; apply frac_val hn
    calc ∑ i, (v i).toNat ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (by intro i _; cases v i <;> decide)
         _ = _ := by simp
  have hpush : M = ∫⁻ k, F k ∂binomial n p := by
    dsimp only [M]; simp_rw [hmean]; exact (count_law X p hi hx).lintegral_comp
      (measurable_of_countable F).aemeasurable
  have hsum (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
      M = ∑ k ∈ Finset.Iic n, binomial n (frac n k) {k} := by
    rw [hpush, binomial_eq_sum_dirac, lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl; intro k hk
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← binomial_singleton]
    exact weighted_atom hn (Finset.mem_Iic.1 hk) h0 h1
  have hend (h : p = 0 ∨ p = 1) : M = 1 := by
    rw [hpush]; rcases h with rfl | rfl
    · rw [(binomial_end n).1, lintegral_dirac]; dsimp only [F]
      have hq : frac n 0 = 0 := Subtype.ext (by simp [frac_val hn (Nat.zero_le n)])
      rw [hq]; simp [binaryRelativeEntropy, binaryRelativeEntropyTerm]
    · rw [(binomial_end n).2, lintegral_dirac]; dsimp only [F]
      have hq : frac n n = 1 := Subtype.ext (by simp [frac_val hn le_rfl, hn.ne'])
      rw [hq]; simp [binaryRelativeEntropy, binaryRelativeEntropyTerm]
  refine ⟨?_, ?_, hend⟩
  · by_cases h : p = 0 ∨ p = 1
    · rw [hend h]; simp
    · have h0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun he ↦ h (.inl (Subtype.ext he.symm)))
      have h1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun he ↦ h (.inr (Subtype.ext he)))
      rw [hsum h0 h1]
      calc _ ≤ ∑ _k ∈ Finset.Iic n, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ ↦
              (measure_mono (subset_univ _)).trans_eq measure_univ
           _ = _ := by simp
  · intro h0 h1; rw [hsum h0 h1]; apply Finset.sum_congr rfl; intro k hk
    rw [binomial_singleton, frac_val hn (Finset.mem_Iic.1 hk)]

end ProbabilityTheory
