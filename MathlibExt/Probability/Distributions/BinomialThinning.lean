/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import MathlibExt.Probability.Distributions.PoissonCountSplitting
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Binomial thinning of count distributions

Binomial thinning keeps each of `y` counted items independently with probability `b ∈ [0, 1]`:
given a count `y` with law `ν` on `ℕ`, the thinned count `ỹ` satisfies `ỹ ∣ y ~ Binomial(y, b)`.
Its law, the binomial thinning of `ν`, has mass

`P(ỹ = k) = ∑ₙ ν{n} · C(n, k) bᵏ (1 - b)ⁿ⁻ᵏ`.

The joint law of `(y, ỹ)` is `ν ⊗ₘ binomialKernel b` and the law of `ỹ` is its second marginal
`binomialKernel b ∘ₘ ν`. Thinning maps `Poisson(a)` to `Poisson(b a)` and the negative binomial
law with size `θ` and mean `μ` to the one with size `θ` and mean `b μ`, it commutes with
mixtures, and it multiplies the mean of every law by `b`.

## Main definitions

* `ProbabilityTheory.binomialKernel b`: the kernel `n ↦ Binomial(n, b)` on `ℕ`.
* `ProbabilityTheory.binomialThinning b ν`: the binomial thinning of a law `ν` on `ℕ`.

## Main results

* `binomialThinning_singleton`: the mass formula `P(ỹ = k) = ∑ₙ ν{n} · C(n, k) bᵏ (1 - b)ⁿ⁻ᵏ`.
* `hasLaw_binomialThinning`: if `(y, ỹ)` has law `ν ⊗ₘ binomialKernel b`, then `ỹ` has law
  `binomialThinning b ν`.
* `binomialThinning_poissonMeasure`: **Poisson thinning.** `Poisson(a)` thins to `Poisson(b a)`.
* `binomialThinning_negBinomialMeasure`: **negative binomial thinning.** The negative binomial law
  with size `θ` and mean `μ` thins to the one with size `θ` and mean `b μ`.
* `binomialThinning_sum`, `binomialThinning_smul`: thinning commutes with countable sums and
  scalar multiples of measures, hence with mixtures.
* `binomialThinning_sum_smul_negBinomialMeasure`: a mixture of negative binomial laws thins to the
  mixture, with the same weights, of the components with means multiplied by `b`.
* `lintegral_binomialThinning`: `E ỹ = b · E y`, in `ℝ≥0∞` (an infinite mean stays infinite for
  `b > 0`).
* `map_sub_binomial`: if `D ~ Binomial(n, p)` then `n - D ~ Binomial(n, 1 - p)`.
* `map_sub_compProd_binomialKernel`: if `y ~ ν` and `d ∣ y ~ Binomial(y, p)`, the count `y - d`
  left after removing the `d` missed items has law `binomialThinning (σ p) ν`, `σ p = 1 - p`.

## Implementation notes

The Poisson case is the first marginal of the Poisson count splitting law
`poissonBinomialSplit_eq_prod`. The negative binomial case uses the size–mean mass function
`negBinomialReal` and the rising-factorial identity `θ⁽ᵐ⁺ᵏ⁾ = θ⁽ᵏ⁾ (θ + k)⁽ᵐ⁾`, which turns the
tail of the thinning sum into the normalization `hasSum_negBinomialPMF` of a negative binomial law
with size `θ + k`.

## References

* D. Gerard, *Data-based RNA-seq simulations by binomial thinning*, BMC Bioinformatics 21 (2020),
  206 (PMC7245910), Lemma 1 and Note 1; after Lemma 1 the main text places its generalizations to
  negative binomial distributions and their mixtures in Additional file 1, Section S1.2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Nat unitInterval ProbabilityTheory

namespace ProbabilityTheory

/-- The binomial kernel on `ℕ` with retention probability `b ∈ [0, 1]`, endpoints included: the
kernel `n ↦ Binomial(n, b)` that sends a count `n` to the binomial law with `n` trials and success
probability `b`. -/
noncomputable def binomialKernel (b : I) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n => binomial n b

@[simp]
theorem binomialKernel_apply (b : I) (n : ℕ) : binomialKernel b n = binomial n b :=
  rfl

instance isMarkovKernel_binomialKernel (b : I) : IsMarkovKernel (binomialKernel b) :=
  ⟨fun n => inferInstanceAs (IsProbabilityMeasure (binomial n b))⟩

/-- **Binomial thinning** of a measure `ν` on `ℕ` with retention probability `b ∈ [0, 1]`,
endpoints included: the composition `binomialKernel b ∘ₘ ν`, which sends a set `A ⊆ ℕ` to
`∫⁻ n, Binomial(n, b) A ∂ν`. The measure `ν` is arbitrary; it need not be finite or a probability
measure. -/
noncomputable def binomialThinning (b : I) (ν : Measure ℕ) : Measure ℕ :=
  binomialKernel b ∘ₘ ν

/-- **Mass function of a binomially thinned count.** For every measure `ν` on `ℕ`, every
`b ∈ [0, 1]` and every `k`, `P(ỹ = k) = ∑ₙ ν{n} · Binomial(n, b){k}`, where
`Binomial(n, b){k} = C(n, k) bᵏ (1 - b)ⁿ⁻ᵏ` vanishes for `n < k`. -/
theorem binomialThinning_singleton (b : I) (ν : Measure ℕ) (k : ℕ) :
    binomialThinning b ν {k} = ∑' n, ν {n} * binomial n b {k} := by
  rw [binomialThinning, Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _),
    lintegral_countable']
  exact tsum_congr fun n => mul_comm _ _

/-- For every s-finite measure `ν` on `ℕ` (`SFinite ν`; every `σ`-finite measure is s-finite) and
every `b ∈ [0, 1]`, the second marginal of the joint measure `ν ⊗ₘ binomialKernel b` of a count and
its binomial thinning is the binomial thinning of `ν`. -/
theorem snd_compProd_binomialKernel (b : I) (ν : Measure ℕ) [SFinite ν] :
    (ν ⊗ₘ binomialKernel b).snd = binomialThinning b ν :=
  Measure.snd_compProd ν (binomialKernel b)

/-- **Law of a binomially thinned count.** If the pair `(Y, Z)` of counts has the joint law
`ν ⊗ₘ binomialKernel b` under `P`, that is, `Y ~ ν` and `Z ∣ Y ~ Binomial(Y, b)` for some
s-finite `ν` and `b ∈ [0, 1]`, then `Z` has law `binomialThinning b ν`. -/
theorem hasLaw_binomialThinning {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y Z : Ω → ℕ} {ν : Measure ℕ} [SFinite ν] {b : I}
    (h : HasLaw (fun ω => (Y ω, Z ω)) (ν ⊗ₘ binomialKernel b) P) :
    HasLaw Z (binomialThinning b ν) P := by
  have h₂ : HasLaw Prod.snd (ν ⊗ₘ binomialKernel b).snd (ν ⊗ₘ binomialKernel b) :=
    hasLaw_map measurable_snd.aemeasurable
  rw [snd_compProd_binomialKernel] at h₂
  exact h₂.comp h

/-- **Binomial thinning of a Poisson law.** For every rate `a ≥ 0` and every `b ∈ [0, 1]`, if
`y ~ Poisson(a)` and `ỹ ∣ y ~ Binomial(y, b)`, then `ỹ ~ Poisson(a b)`. The endpoint
probabilities and rate zero are included: `b = 0` or `a = 0` gives `Poisson(0)`, and `b = 1` gives
`Poisson(a)`.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Lemma 1. -/
theorem binomialThinning_poissonMeasure (a : ℝ≥0) (b : I) :
    binomialThinning b (poissonMeasure a) = poissonMeasure (unitInterval.toNNReal b * a) := by
  have h := congrArg (Measure.map Prod.fst) (poissonBinomialSplit_eq_prod a b)
  rw [Measure.map_fst_prod, measure_univ, one_smul, poissonBinomialSplit,
    Measure.map_map measurable_fst (measurable_of_countable _)] at h
  rw [← h, ← snd_compProd_binomialKernel]
  rfl

/-- For size `θ > 0`, mean `μ ≥ 0` and `b ∈ [0, 1]`, one term of the negative binomial thinning sum
at the count `m + k`, regrouped as the target mass at `k` times the mass at `m` of a negative
binomial law with size `θ + k`. -/
private theorem negBinomialReal_add_mul_binomial {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (b : I)
    (k m : ℕ) :
    negBinomialReal θ μ (m + k) *
        (((m + k).choose k : ℝ) * (b : ℝ) ^ k * (1 - (b : ℝ)) ^ (m + k - k)) =
      negBinomialReal θ (b * μ) k * negBinomialPMF (θ + k) ((θ + b * μ) / (θ + μ)) m := by
  have hb0 : (0 : ℝ) ≤ b := b.2.1
  have hs : 0 < θ + μ := by linarith
  have ht : 0 < θ + b * μ := add_pos_of_pos_of_nonneg hθ (mul_nonneg hb0 hμ)
  have hpoch : (ascPochhammer ℝ (m + k)).eval θ =
      (ascPochhammer ℝ k).eval θ * (ascPochhammer ℝ m).eval (θ + k) := by
    have h := congrArg (Polynomial.eval θ) (ascPochhammer_mul ℝ k m)
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast] at h
    rw [add_comm m k, ← h]
  have hchoose : ((m + k).choose k : ℝ) * (k ! : ℝ) * (m ! : ℝ) = ((m + k)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hθpow : (θ / (θ + μ)) ^ θ =
      (θ / (θ + b * μ)) ^ θ * ((θ + b * μ) / (θ + μ)) ^ θ := by
    rw [← Real.mul_rpow (div_nonneg hθ.le ht.le) (div_nonneg ht.le hs.le)]
    congr 1
    field_simp
  have hppow : ((θ + b * μ) / (θ + μ)) ^ (θ + k) =
      ((θ + b * μ) / (θ + μ)) ^ θ * ((θ + b * μ) / (θ + μ)) ^ k := by
    rw [Real.rpow_add (div_pos ht hs), Real.rpow_natCast]
  have h1p : 1 - (θ + b * μ) / (θ + μ) = (1 - b) * (μ / (θ + μ)) := by
    field_simp
    ring
  have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hm : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hc : ((m + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k m)).ne'
  have hfac : ((m + k)! : ℝ)⁻¹ * ((m + k).choose k : ℝ) = (k ! : ℝ)⁻¹ * (m ! : ℝ)⁻¹ := by
    rw [← hchoose]
    field_simp
  have hq : (b * μ / (θ + b * μ)) ^ k * ((θ + b * μ) / (θ + μ)) ^ k =
      (b * μ / (θ + μ)) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  unfold negBinomialReal negBinomialPMF
  rw [hpoch, hθpow, hppow, h1p, mul_pow (1 - (b : ℝ)) (μ / (θ + μ)) m, Nat.add_sub_cancel]
  linear_combination
    ((ascPochhammer ℝ k).eval θ * (ascPochhammer ℝ m).eval (θ + k) * (θ / (θ + b * μ)) ^ θ *
        ((θ + b * μ) / (θ + μ)) ^ θ * (μ / (θ + μ)) ^ (m + k) * (b : ℝ) ^ k * (1 - b) ^ m) * hfac -
      ((ascPochhammer ℝ k).eval θ * (k ! : ℝ)⁻¹ * (θ / (θ + b * μ)) ^ θ *
        (ascPochhammer ℝ m).eval (θ + k) * (m ! : ℝ)⁻¹ * ((θ + b * μ) / (θ + μ)) ^ θ *
        (1 - (b : ℝ)) ^ m * (μ / (θ + μ)) ^ m) * hq

/-- **Negative binomial thinning sum.** For size `θ > 0`, mean `μ ≥ 0`, `b ∈ [0, 1]` and every
`k`, `∑ₙ NB(n; θ, μ) · C(n, k) bᵏ (1 - b)ⁿ⁻ᵏ = NB(k; θ, b μ)`, where `NB(n; θ, μ)` is the
negative binomial mass with size `θ` and mean `μ` (`negBinomialReal`). -/
theorem hasSum_negBinomialReal_mul_binomial {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (b : I)
    (k : ℕ) :
    HasSum (fun n => negBinomialReal θ μ n *
        ((n.choose k : ℝ) * (b : ℝ) ^ k * (1 - (b : ℝ)) ^ (n - k)))
      (negBinomialReal θ (b * μ) k) := by
  have hb0 : (0 : ℝ) ≤ b := b.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hs : 0 < θ + μ := by linarith
  have ht : 0 < θ + b * μ := add_pos_of_pos_of_nonneg hθ (mul_nonneg hb0 hμ)
  have hz : ∀ i ∈ Finset.range k, negBinomialReal θ μ i *
      ((i.choose k : ℝ) * (b : ℝ) ^ k * (1 - (b : ℝ)) ^ (i - k)) = 0 := by
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero hz, sub_zero]
  have hp : 0 < (θ + b * μ) / (θ + μ) := div_pos ht hs
  have hp1 : (θ + b * μ) / (θ + μ) ≤ 1 := by
    rw [div_le_one hs]
    nlinarith
  have hθk : 0 < θ + k := by positivity
  have h := (hasSum_negBinomialPMF hθk hp hp1).mul_left (negBinomialReal θ (b * μ) k)
  rw [mul_one] at h
  convert h using 1
  funext m
  exact negBinomialReal_add_mul_binomial hθ hμ b k m

/-- **Binomial thinning of a negative binomial law.** For size `θ > 0`, mean `μ ≥ 0` and
`b ∈ [0, 1]`, if `y` is negative binomial with size `θ` and mean `μ`, with mass
`NB(k; θ, μ) = θ⁽ᵏ⁾ / k! · (θ / (θ + μ)) ^ θ · (μ / (θ + μ)) ^ k`, and `ỹ ∣ y ~ Binomial(y, b)`,
then `ỹ` is negative binomial with the same size `θ` and mean `b μ`. The endpoints are included:
for `b = 0` or `μ = 0` the result is the negative binomial law with size `θ` and mean `0`.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910); after Lemma 1 the main text places its generalization to negative
binomial distributions in Additional file 1, Section S1.2. -/
theorem binomialThinning_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (b : I) :
    binomialThinning b (negBinomialMeasure θ μ) = negBinomialMeasure θ (b * μ) := by
  apply Measure.ext_of_singleton
  intro k
  have h := hasSum_negBinomialReal_mul_binomial hθ hμ b k
  rw [binomialThinning_singleton, negBinomialMeasure_singleton, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (negBinomialReal_nonneg hθ hμ n) binomial_nonneg) h.summable]
  refine tsum_congr fun n => ?_
  rw [negBinomialMeasure_singleton, binomial_singleton,
    ENNReal.ofReal_mul (negBinomialReal_nonneg hθ hμ n)]

/-- **Thinning commutes with sums of measures.** For every family `ν i` of measures on `ℕ`,
indexed by any type, `binomialThinning b (∑ i, ν i) = ∑ i, binomialThinning b (ν i)`, with
`Measure.sum`. -/
theorem binomialThinning_sum {ι : Type*} (b : I) (ν : ι → Measure ℕ) :
    binomialThinning b (Measure.sum ν) = Measure.sum fun i => binomialThinning b (ν i) :=
  Measure.bind_sum ν (binomialKernel b) (Kernel.aemeasurable _)

/-- **Thinning commutes with scalar multiples.** For every measure `ν` on `ℕ`, every `b ∈ [0, 1]`
and every `c ∈ [0, ∞]`, `binomialThinning b (c • ν) = c • binomialThinning b ν`. -/
theorem binomialThinning_smul (b : I) (c : ℝ≥0∞) (ν : Measure ℕ) :
    binomialThinning b (c • ν) = c • binomialThinning b ν :=
  Measure.bind_smul c ν (Kernel.aemeasurable _)

/-- **Binomial thinning of a negative binomial mixture.** Let `y` have the mixture law
`∑ i, w i • NB(θ i, μ i)` over any index type (finite or countable for a mixture law), with
weights `w i ∈ [0, ∞]` (summing to `1` for a probability mixture), sizes `θ i > 0` and means
`μ i ≥ 0`, and let `ỹ ∣ y ~ Binomial(y, b)` with `b ∈ [0, 1]`. Then `ỹ` has the mixture law
`∑ i, w i • NB(θ i, b μ i)`: the weights and sizes are unchanged and the thinning multiplies the
mean of every component by `b`.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910); after Lemma 1 the main text places its generalization to mixtures of
negative binomial distributions in Additional file 1, Section S1.2. -/
theorem binomialThinning_sum_smul_negBinomialMeasure {ι : Type*} (b : I) (w : ι → ℝ≥0∞)
    {θ μ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hμ : ∀ i, 0 ≤ μ i) :
    binomialThinning b (Measure.sum fun i => w i • negBinomialMeasure (θ i) (μ i)) =
      Measure.sum fun i => w i • negBinomialMeasure (θ i) (b * μ i) := by
  rw [binomialThinning_sum]
  congr 1
  funext i
  rw [binomialThinning_smul, binomialThinning_negBinomialMeasure (hθ i) (hμ i)]

/-- **Mean of a binomial law in `ℝ≥0∞`.** For every `n` and every `b ∈ [0, 1]`,
`∫⁻ k, k ∂Binomial(n, b) = b n`. -/
theorem lintegral_natCast_binomial (n : ℕ) (b : I) :
    ∫⁻ k, (k : ℝ≥0∞) ∂binomial n b = ENNReal.ofReal b * n := by
  have hX : HasLaw (fun k : ℕ => (k : ℝ)) ((binomial n b).map (Nat.cast : ℕ → ℝ))
      (binomial n b) :=
    hasLaw_map (measurable_of_countable _).aemeasurable
  have hmean := integral_of_hasLaw_binomial hX
  have h := ofReal_integral_eq_lintegral_ofReal
    (integrable_binomial (n := n) (p := b) (fun k : ℕ => (k : ℝ)))
    (ae_of_all (binomial n b) fun k => by simp)
  simp only [ENNReal.ofReal_natCast] at h
  rw [← h, hmean, ENNReal.ofReal_mul b.2.1, ENNReal.ofReal_natCast]

/-- **Thinning scales the mean.** For every measure `ν` on `ℕ` and `b ∈ [0, 1]`,
`∫⁻ k, k ∂(binomialThinning b ν) = b · ∫⁻ n, n ∂ν` in `ℝ≥0∞`: if `y ~ ν` and
`ỹ ∣ y ~ Binomial(y, b)`, then `E ỹ = b E y`, by the law of total expectation. No finiteness of
the mean is assumed; an infinite mean `E y = ∞` gives `E ỹ = ∞` for `b > 0` and `E ỹ = 0` for
`b = 0`.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Note 1 after Eq. (2) (law of total expectation). -/
theorem lintegral_binomialThinning (b : I) (ν : Measure ℕ) :
    ∫⁻ k, (k : ℝ≥0∞) ∂binomialThinning b ν = ENNReal.ofReal b * ∫⁻ n, (n : ℝ≥0∞) ∂ν := by
  rw [binomialThinning, Measure.lintegral_bind (Kernel.aemeasurable _)
    (measurable_of_countable _).aemeasurable]
  simp only [binomialKernel_apply, lintegral_natCast_binomial]
  rw [lintegral_const_mul _ (measurable_of_countable _)]

/-- **Binomial symmetry.** For every `n` and every `p ∈ [0, 1]`, if `D ~ Binomial(n, p)` then
`n - D ~ Binomial(n, 1 - p)`: the image of `Binomial(n, p)` under `d ↦ n - d` is
`Binomial(n, σ p)`, with `σ p = 1 - p`.

Source: derived here, from `C(n, n - k) = C(n, k)`. -/
theorem map_sub_binomial (n : ℕ) (p : I) :
    (binomial n p).map (fun d => n - d) = binomial n (σ p) := by
  have hmap : ∀ (c : ℝ≥0∞) (d : ℕ),
      (c • Measure.dirac d).map (fun d : ℕ => n - d) = c • Measure.dirac (n - d) := by
    intro c d
    rw [Measure.map_smul, Measure.map_dirac' (measurable_of_countable _)]
    exact (measurable_of_countable _).aemeasurable
  rw [binomial_eq_sum_dirac, binomial_eq_sum_dirac, Measure.map_finset_sum .of_discrete]
  simp only [hmap]
  refine Finset.sum_nbij' (fun d => n - d) (fun d => n - d) ?_ ?_ ?_ ?_ ?_
  · intro d _
    simp
  · intro d _
    simp
  · intro d hd
    simp only [Finset.mem_Iic] at hd
    simp [Nat.sub_sub_self hd]
  · intro d hd
    simp only [Finset.mem_Iic] at hd
    simp [Nat.sub_sub_self hd]
  · intro d hd
    simp only [Finset.mem_Iic] at hd
    rw [Nat.sub_sub_self hd, Nat.choose_symm hd, unitInterval.coe_symm_eq, sub_sub_cancel]
    ring_nf

/-- **Removing binomially missed items is binomial thinning.** For every s-finite measure `ν` on
`ℕ` and every `p ∈ [0, 1]`, the image of the measure `ν ⊗ₘ binomialKernel p` under
`(y, d) ↦ y - d` is `binomialThinning (σ p) ν`, the binomial thinning with retention probability
`σ p = 1 - p`. For a probability law `ν`: if `y ~ ν` and `d ∣ y ~ Binomial(y, p)`, each of the `y`
items being missed independently with probability `p`, the count `y - d` of items kept has law
`binomialThinning (σ p) ν`.

Source: derived here, from `map_sub_binomial`. -/
theorem map_sub_compProd_binomialKernel (p : I) (ν : Measure ℕ) [SFinite ν] :
    (ν ⊗ₘ binomialKernel p).map (fun x => x.1 - x.2) = binomialThinning (σ p) ν := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
    Measure.compProd_apply (MeasurableSet.of_discrete), binomialThinning,
    Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _)]
  refine lintegral_congr fun n => ?_
  rw [binomialKernel_apply, binomialKernel_apply, ← map_sub_binomial,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  rfl

end ProbabilityTheory
