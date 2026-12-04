/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer
import MathlibExt.Probability.Distributions.BetaVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beta-binomial estimation of the beneficial mutation supply from soft sweeps

Two distinct point mutations, alleles `1` and `2`, produce the same beneficial phenotype, each at
rate `μ` per genome per generation in a population of effective size `N_e`, and `θ = 2 N_e μ`.
Following Pennings, Kryazhimskiy and Wakeley (2014), `θ / 2` is the total population-wide
beneficial mutation rate, the supply. After the beneficial phenotype has swept to fixation, the
source relies on two strong-selection approximations (Pennings and Hermisson 2006), which this
file takes as the models it works in:

* the partition of a sample of `n` beneficial sequences by mutational origin follows the Ewens
  sampling formula `ewensProb θ` of `MathlibExt.Biology.PopulationGenetics.Ewens`;
* the frequency `X` of allele `1` among beneficial copies has the law `Beta(θ / 2, θ / 2)`, and
  given `X` the number of copies of allele `1` in a sample of `n` sequences is `Bin(n, X)`.

## Main definitions

* `singleOriginProb θ n`: the Ewens probability that the `n` sampled sequences have one origin.
* `alleleCountLaw θ n`: the law of the allele-`1` count in one sample under the beta model.
* `supplyLikelihood n k θ`: the source's Equation (1), a product of beta-binomial masses.
* `IsSupplyMLE`, `supplyEstimate`, `effectiveSizeEstimate`: a maximizer `θhat` of the likelihood,
  the estimated supply `θhat / 2` and the estimated effective size `θhat / (2 μ)`.
* `numOrigins origin`: the number of mutational origins represented in a sample.

## Main results

* `singleOriginProb_eq_prod`, `singleOriginProb_eq_gamma`: for `θ > 0` and `n ≥ 1`, the
  single-origin probability is `∏_{i=1}^{n-1} i / (i + θ) = Γ(n) Γ(1 + θ) / Γ(n + θ)`.
* `sum_ewensProb_two_le_card`: for `θ > 0` and `n ≥ 1`, the Ewens probability of at least two
  origins is `1 - singleOriginProb θ n`.
* `alleleCountLaw_singleton`: for `θ > 0`, the allele-`1` count has the beta-binomial mass
  `betaBinomialPMF n (θ / 2) (θ / 2) k`.
* `supplyLikelihood_eq_beta`: for `θ > 0`, Equation (1) in beta-function form
  `∏ᵢ C(nᵢ, kᵢ) B(kᵢ + θ/2, nᵢ - kᵢ + θ/2) / B(θ/2, θ/2)`.
* `pi_alleleCountLaw_singleton`: for `θ > 0`, the likelihood is the probability of the observed
  counts when the populations are independent.
* `effectiveSizeEstimate_eq_iff`, `supplyEstimate_eq_mul`: for `μ ≠ 0`,
  `effectiveSizeEstimate μ θ = N` exactly when `θ = 2 N μ`, and then `supplyEstimate θ = N μ`.
* `supplyLikelihood_strictAntiOn_of_monomorphic`, `not_isSupplyMLE_of_monomorphic`: if every
  sample carries a single allele and some sample has at least two sequences, the likelihood is
  strictly decreasing on `θ > 0`, so no maximizer exists.
* `two_le_numOrigins_of_allele_ne`, `two_le_numOrigins_of_polymorphic`: a sample containing both
  alleles has at least two mutational origins (a soft sweep), whatever the approximation.
* `exists_numOrigins_eq_one_and_two`: a sample of at least two sequences that carry one allele is
  compatible with one origin and with two.

The derivation of the two approximations from the sweep (the strong-selection Hoppe-urn argument
and the labelling of origins by allele), the HIV data and the numerical fit are not formalized.

## References

* P. S. Pennings, S. Kryazhimskiy and J. Wakeley, *Loss and recovery of genetic diversity in
  adapting populations of HIV*, PLoS Genetics 10 (2014), e1004000, doi:10.1371/journal.pgen.1004000,
  Methods, *Estimating the supply rate of resistance mutations*, Equation (1).
* P. S. Pennings and J. Hermisson, *Soft sweeps II: molecular population genetics of adaptation
  from recurrent mutation or migration*, Molecular Biology and Evolution 23 (2006), 1076–1084.
* W. J. Ewens, *The sampling theory of selectively neutral alleles*, Theoret. Population Biol. 3
  (1972), 87–112.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Ewens (ewensProb sum_ewensProb)
open Cslib.MachineLearning.Bayesian (binomialKernel binomialKernel_comp_betaMeasure)

namespace Domains.Biology.PopulationGenetics.SoftSweepMutationSupply

/-! ### The number of mutational origins in a sample -/

/-- **Single-origin probability.** For a real `θ` and a sample size `n`, the total Ewens sampling
formula weight `ewensProb θ π` of the partitions `π` of `n` with exactly one part: the probability
that all `n` sampled beneficial sequences descend from a single mutational origin (a hard sweep in
the sample) when their partition by origin follows the Ewens sampling formula with parameter `θ`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, last
paragraph, following Pennings and Hermisson (2006). -/
def singleOriginProb (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ π : n.Partition with π.parts.card = 1, ewensProb θ π

/-- For `n ≠ 0` the only partition of `n` with one part is `Nat.Partition.indiscrete n`. -/
private lemma filter_card_eq_one {n : ℕ} (hn : n ≠ 0) :
    (univ.filter fun π : n.Partition => π.parts.card = 1) = {Nat.Partition.indiscrete n} := by
  ext π
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
    have hs := π.parts_sum
    rw [ha, Multiset.sum_singleton] at hs
    apply Nat.Partition.ext
    rw [ha, Nat.Partition.indiscrete_parts hn, hs]
  · rintro rfl
    rw [Nat.Partition.indiscrete_parts hn, Multiset.card_singleton]

private lemma ewensProb_indiscrete {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    ewensProb θ (Nat.Partition.indiscrete (m + 1)) =
      (m.factorial : ℝ) / (ascPochhammer ℝ m).eval (θ + 1) := by
  unfold ewensProb
  rw [Nat.Partition.indiscrete_parts (Nat.succ_ne_zero m)]
  simp only [Multiset.toFinset_singleton, prod_singleton, Multiset.count_singleton_self, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.factorial_succ]
  have h1 : 0 < (ascPochhammer ℝ m).eval (θ + 1) := ascPochhammer_pos m _ (by linarith)
  push_cast
  field_simp

private lemma prod_Ico_div_add {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    ∏ i ∈ Ico 1 (m + 1), (i : ℝ) / (i + θ) =
      (m.factorial : ℝ) / (ascPochhammer ℝ m).eval (θ + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Ico_succ_top (by omega), ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    have h1 : 0 < (ascPochhammer ℝ m).eval (θ + 1) := ascPochhammer_pos m _ (by linarith)
    have h2 : 0 < θ + 1 + m := by positivity
    push_cast
    field_simp
    ring

/-- **Single-origin probability as a product.** For a real `θ > 0` and a natural number `n ≥ 1`,
`singleOriginProb θ n = ∏_{i=1}^{n-1} i / (i + θ)`, the product running over `i ∈ [1, n)`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, last
paragraph, following Pennings and Hermisson (2006); the value of Ewens' formula at the partition
with one part (Ewens 1972). -/
theorem singleOriginProb_eq_prod {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    singleOriginProb θ n = ∏ i ∈ Ico 1 n, (i : ℝ) / (i + θ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [singleOriginProb, filter_card_eq_one (Nat.succ_ne_zero m), sum_singleton,
    ewensProb_indiscrete hθ m, prod_Ico_div_add hθ m]

/-- **Single-origin probability as a gamma ratio.** For a real `θ > 0` and a natural number
`n ≥ 1`, `singleOriginProb θ n = Γ(n) Γ(1 + θ) / Γ(n + θ)`, with `Γ` the real gamma function.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, last
paragraph, following Pennings and Hermisson (2006). -/
theorem singleOriginProb_eq_gamma {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    singleOriginProb θ n = Real.Gamma n * Real.Gamma (1 + θ) / Real.Gamma (n + θ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [singleOriginProb, filter_card_eq_one (Nat.succ_ne_zero m), sum_singleton,
    ewensProb_indiscrete hθ m]
  have hG : Real.Gamma ((m + 1 : ℕ) + θ) =
      (ascPochhammer ℝ m).eval (θ + 1) * Real.Gamma (1 + θ) := by
    rw [show ((m + 1 : ℕ) : ℝ) + θ = (1 + θ) + m by push_cast; ring,
      Real.Gamma_add_nat_eq m (fun j _ => by positivity), add_comm 1 θ]
  rw [hG, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h1 : 0 < (ascPochhammer ℝ m).eval (θ + 1) := ascPochhammer_pos m _ (by linarith)
  have h2 : 0 < Real.Gamma (1 + θ) := Real.Gamma_pos_of_pos (by linarith)
  field_simp

/-- **Probability of at least two origins.** For a real `θ > 0` and a natural number `n ≥ 1`, the
total Ewens weight `ewensProb θ π` of the partitions `π` of `n` with at least two parts (a soft
sweep in the sample) is `1 - singleOriginProb θ n`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, last
paragraph. -/
theorem sum_ewensProb_two_le_card {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ π : n.Partition with 2 ≤ π.parts.card, ewensProb θ π = 1 - singleOriginProb θ n := by
  rw [← sum_ewensProb θ hθ n, singleOriginProb,
    ← sum_filter_add_sum_filter_not univ (fun π : n.Partition => π.parts.card = 1)]
  have hf : (univ.filter fun π : n.Partition => ¬π.parts.card = 1) =
      univ.filter fun π : n.Partition => 2 ≤ π.parts.card := by
    ext π
    simp only [mem_filter, mem_univ, true_and]
    have hpos : π.parts.card ≠ 0 := by
      intro h0
      have hs := π.parts_sum
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
      omega
    omega
  rw [hf]
  ring

/-! ### The beta model of the allele frequency and the likelihood -/

/-- **Law of the allele-`1` count in one sample.** For a real `θ` and a sample size `n`, the law on
`ℕ` of the number of copies of allele `1` among `n` sampled beneficial sequences when the
frequency `X` of allele `1` among beneficial copies has the law `Beta(θ / 2, θ / 2)` and, given
`X`, the count is `Bin(n, X)`: the binomial kernel composed with `betaMeasure (θ / 2) (θ / 2)`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
def alleleCountLaw (θ : ℝ) (n : ℕ) : Measure ℕ :=
  binomialKernel n ∘ₘ betaMeasure (θ / 2) (θ / 2)

/-- **The allele-count law is a probability measure.** For a real `θ > 0` and a natural number
`n`, `alleleCountLaw θ n` is a probability measure.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
theorem isProbabilityMeasure_alleleCountLaw {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    IsProbabilityMeasure (alleleCountLaw θ n) := by
  have := isProbabilityMeasureBeta (α := θ / 2) (β := θ / 2) (by positivity) (by positivity)
  unfold alleleCountLaw
  infer_instance

/-- **The allele-`1` count is beta-binomial.** For a real `θ > 0` and natural numbers `n` and
`k`, the probability that `alleleCountLaw θ n` gives exactly `k` copies of allele `1` is the
beta-binomial mass `betaBinomialPMF n (θ / 2) (θ / 2) k`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
theorem alleleCountLaw_singleton {θ : ℝ} (hθ : 0 < θ) (n k : ℕ) :
    alleleCountLaw θ n {k} = ENNReal.ofReal (betaBinomialPMF n (θ / 2) (θ / 2) k) := by
  rw [alleleCountLaw, binomialKernel_comp_betaMeasure (by positivity) (by positivity),
    choose_mul_beta_div_beta_eq_betaBinomialPMF (by positivity) (by positivity)]

/-- **The beta-binomial likelihood of the supply.** For a finite type `ι` of populations, sample
sizes `n i`, allele-`1` counts `k i` and a real `θ`, the product over `i` of the beta-binomial
masses `betaBinomialPMF (n i) (θ / 2) (θ / 2) (k i)`, that is of
`C(n i, k i) (θ / 2)⁽ᵏ⁾ (θ / 2)⁽ⁿ⁻ᵏ⁾ / (θ / 2 + θ / 2)⁽ⁿ⁾` with `n = n i`, `k = k i`, natural
subtraction and `x⁽ʲ⁾ = x (x + 1) ⋯ (x + j - 1)` the rising factorial.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*, Equation (1). -/
def supplyLikelihood {ι : Type*} [Fintype ι] (n k : ι → ℕ) (θ : ℝ) : ℝ :=
  ∏ i, betaBinomialPMF (n i) (θ / 2) (θ / 2) (k i)

/-- **Equation (1) in beta-function form.** For a finite type `ι`, maps `n k : ι → ℕ` and a real
`θ > 0`, `supplyLikelihood n k θ = ∏ i, C(n i, k i) B(k i + θ / 2, (n i - k i) + θ / 2) /
B(θ / 2, θ / 2)`, with `B` the beta function `ProbabilityTheory.beta` and natural subtraction
`n i - k i` (a factor with `k i > n i` vanishes on both sides).

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*, Equation (1). -/
theorem supplyLikelihood_eq_beta {ι : Type*} [Fintype ι] (n k : ι → ℕ) {θ : ℝ} (hθ : 0 < θ) :
    supplyLikelihood n k θ =
      ∏ i, ((n i).choose (k i) : ℝ) *
        (beta (k i + θ / 2) ((n i - k i : ℕ) + θ / 2) / beta (θ / 2) (θ / 2)) := by
  unfold supplyLikelihood
  refine prod_congr rfl fun i _ => ?_
  rw [← choose_mul_beta_div_beta_eq_betaBinomialPMF (by positivity) (by positivity),
    add_comm (θ / 2) (k i : ℝ), add_comm (θ / 2) ((n i - k i : ℕ) : ℝ)]

private lemma betaBinomialPMF_nonneg {a : ℝ} (ha : 0 < a) (n k : ℕ) :
    0 ≤ betaBinomialPMF n a a k := by
  unfold betaBinomialPMF
  have h1 := ascPochhammer_pos k a ha
  have h2 := ascPochhammer_pos (n - k) a ha
  have h3 := ascPochhammer_pos n (a + a) (by positivity)
  positivity

/-- **The likelihood is the probability of the observed counts.** For a finite type `ι` of
populations, maps `n k : ι → ℕ` and a real `θ > 0`, the product measure
`Measure.pi (fun i => alleleCountLaw θ (n i))` (independent populations) gives the count vector
`k` the probability `supplyLikelihood n k θ`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*, Equation (1). -/
theorem pi_alleleCountLaw_singleton {ι : Type*} [Fintype ι] (n k : ι → ℕ) {θ : ℝ}
    (hθ : 0 < θ) :
    Measure.pi (fun i => alleleCountLaw θ (n i)) {k} =
      ENNReal.ofReal (supplyLikelihood n k θ) := by
  have := fun i => isProbabilityMeasure_alleleCountLaw hθ (n i)
  rw [Measure.pi_singleton, supplyLikelihood,
    ENNReal.ofReal_prod_of_nonneg fun i _ => betaBinomialPMF_nonneg (by positivity) _ _]
  exact prod_congr rfl fun i _ => alleleCountLaw_singleton hθ (n i) (k i)

/-! ### Maximum likelihood and the derived estimates -/

/-- **Maximum-likelihood estimate of `θ`.** For a finite type `ι` of populations, sample sizes
`n i` and allele-`1` counts `k i`, a real `θhat` is a maximum-likelihood estimate when `θhat > 0`
and `supplyLikelihood n k θ ≤ supplyLikelihood n k θhat` for every real `θ > 0`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
def IsSupplyMLE {ι : Type*} [Fintype ι] (n k : ι → ℕ) (θhat : ℝ) : Prop :=
  0 < θhat ∧ ∀ θ, 0 < θ → supplyLikelihood n k θ ≤ supplyLikelihood n k θhat

/-- **Estimated supply.** For a real `θhat`, the estimated population-wide beneficial mutation
rate `θhat / 2`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
def supplyEstimate (θhat : ℝ) : ℝ :=
  θhat / 2

/-- **Estimated effective population size.** For reals `μ` (the mutation rate per genome per
generation to each of the two alleles) and `θhat`, the estimate `θhat / (2 μ)` of the effective
population size relevant for adaptation.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
def effectiveSizeEstimate (μ θhat : ℝ) : ℝ :=
  θhat / (2 * μ)

/-- **The effective-size estimate inverts `θ = 2 N_e μ`.** For reals `μ ≠ 0`, `θ` and `N`,
`effectiveSizeEstimate μ θ = N` if and only if `θ = 2 * N * μ`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
theorem effectiveSizeEstimate_eq_iff {μ θ N : ℝ} (hμ : μ ≠ 0) :
    effectiveSizeEstimate μ θ = N ↔ θ = 2 * N * μ := by
  unfold effectiveSizeEstimate
  constructor
  · intro h
    rw [← h]
    field_simp
  · rintro rfl
    field_simp

/-- **The supply is `N_e μ`.** For reals `θ`, `N` and `μ` with `θ = 2 * N * μ`,
`supplyEstimate θ = N * μ`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Methods, *Estimating
the supply rate of resistance mutations*. -/
theorem supplyEstimate_eq_mul {θ N μ : ℝ} (h : θ = 2 * N * μ) : supplyEstimate θ = N * μ := by
  unfold supplyEstimate
  rw [h]
  ring

/-- The beta-binomial mass of a sample carrying one allele, `a⁽ⁿ⁾ / (a + a)⁽ⁿ⁾`. -/
private def monoMass (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + a)

private lemma betaBinomialPMF_zero_eq (n : ℕ) (a : ℝ) : betaBinomialPMF n a a 0 = monoMass a n := by
  simp [betaBinomialPMF, monoMass]

private lemma betaBinomialPMF_self_eq (n : ℕ) (a : ℝ) : betaBinomialPMF n a a n = monoMass a n := by
  simp [betaBinomialPMF, monoMass]

private lemma monoMass_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < monoMass a n :=
  div_pos (ascPochhammer_pos n a ha) (ascPochhammer_pos n (a + a) (by positivity))

private lemma monoMass_succ {a : ℝ} (ha : 0 < a) (m : ℕ) :
    monoMass a (m + 1) = monoMass a m * ((a + m) / (a + a + m)) := by
  unfold monoMass
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  have h1 := (ascPochhammer_pos m (a + a) (by positivity)).ne'
  have h2 : a + a + (m : ℝ) ≠ 0 := by positivity
  field_simp

private lemma factor_le {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    (b + c) / (b + b + c) ≤ (a + c) / (a + a + c) := by
  have hb : 0 < b := ha.trans_le hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hab hc]

private lemma factor_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    (b + c) / (b + b + c) < (a + c) / (a + a + c) := by
  have hb : 0 < b := ha.trans hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hab hc]

private lemma monoMass_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    monoMass b m ≤ monoMass a m := by
  induction m with
  | zero => simp [monoMass]
  | succ m ih =>
    have hb : 0 < b := ha.trans_le hab
    rw [monoMass_succ ha, monoMass_succ hb]
    exact mul_le_mul ih (factor_le ha hab (Nat.cast_nonneg m)) (by positivity)
      (monoMass_pos ha m).le

private lemma monoMass_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) {m : ℕ} (hm : 2 ≤ m) :
    monoMass b m < monoMass a m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
  have hb : 0 < b := ha.trans hab
  rw [monoMass_succ ha, monoMass_succ hb]
  have hc : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  calc monoMass b (j + 1) * ((b + ((j + 1 : ℕ) : ℝ)) / (b + b + ((j + 1 : ℕ) : ℝ)))
      < monoMass b (j + 1) * ((a + ((j + 1 : ℕ) : ℝ)) / (a + a + ((j + 1 : ℕ) : ℝ))) :=
        mul_lt_mul_of_pos_left (factor_lt ha hab hc) (monoMass_pos hb _)
    _ ≤ monoMass a (j + 1) * ((a + ((j + 1 : ℕ) : ℝ)) / (a + a + ((j + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right (monoMass_anti ha hab.le _) (by positivity)

/-- **Without a two-allele sample the likelihood decreases.** Let `ι` be a finite type and
`n k : ι → ℕ`. If every sample carries a single allele (`k i = 0` or `k i = n i` for every `i`)
and some sample has at least two sequences (`2 ≤ n i` for some `i`), then `supplyLikelihood n k`
is strictly decreasing on the reals `θ > 0`.

Derived here, not stated in the source: Pennings, Kryazhimskiy and Wakeley (2014), Methods,
maximize Equation (1) for data in which 7 of 17 samples carry both alleles. -/
theorem supplyLikelihood_strictAntiOn_of_monomorphic {ι : Type*} [Fintype ι] {n k : ι → ℕ}
    (hmono : ∀ i, k i = 0 ∨ k i = n i) (htwo : ∃ i, 2 ≤ n i) :
    StrictAntiOn (supplyLikelihood n k) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ h12
  have h₁' : (0 : ℝ) < θ₁ := h₁
  have h₂' : (0 : ℝ) < θ₂ := h₂
  have hfac : ∀ θ, supplyLikelihood n k θ = ∏ i, monoMass (θ / 2) (n i) := by
    intro θ
    unfold supplyLikelihood
    refine prod_congr rfl fun i _ => ?_
    rcases hmono i with h | h <;> rw [h]
    · exact betaBinomialPMF_zero_eq _ _
    · exact betaBinomialPMF_self_eq _ _
  rw [hfac, hfac]
  obtain ⟨i₀, hi₀⟩ := htwo
  have ha : 0 < θ₁ / 2 := by positivity
  have hab : θ₁ / 2 < θ₂ / 2 := by linarith
  exact prod_lt_prod₀ (fun i _ => monoMass_pos (by positivity) _)
    (fun i _ => monoMass_anti ha hab.le _) ⟨i₀, mem_univ _, monoMass_strictAnti ha hab hi₀⟩

/-- **Without a two-allele sample there is no maximum-likelihood estimate.** Let `ι` be a finite
type and `n k : ι → ℕ`. If `k i = 0` or `k i = n i` for every `i` and `2 ≤ n i` for some `i`, then
no real `θhat` satisfies `IsSupplyMLE n k θhat`.

Derived here, not stated in the source: Pennings, Kryazhimskiy and Wakeley (2014), Methods,
maximize Equation (1) for data in which 7 of 17 samples carry both alleles. -/
theorem not_isSupplyMLE_of_monomorphic {ι : Type*} [Fintype ι] {n k : ι → ℕ}
    (hmono : ∀ i, k i = 0 ∨ k i = n i) (htwo : ∃ i, 2 ≤ n i) (θhat : ℝ) :
    ¬IsSupplyMLE n k θhat := by
  rintro ⟨hpos, hmax⟩
  have hle := hmax (θhat / 2) (by positivity)
  have hlt := supplyLikelihood_strictAntiOn_of_monomorphic hmono htwo
    (show θhat / 2 ∈ Set.Ioi 0 from by simp only [Set.mem_Ioi]; positivity)
    (show θhat ∈ Set.Ioi 0 from hpos) (by linarith)
  linarith

/-! ### Two alleles in a sample prove a soft sweep -/

/-- **Number of mutational origins in a sample.** For a finite type `S` of sampled beneficial
sequences, a type `O` of mutational origins with decidable equality and a map `origin : S → O`
sending each sampled sequence to the mutation event it descends from, the number of distinct
origins `origin s` with `s : S`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results,
*Estimating Nₑ from the frequency of soft sweeps*. -/
def numOrigins {S O : Type*} [Fintype S] [DecidableEq O] (origin : S → O) : ℕ :=
  (univ.image origin).card

/-- **Two alleles prove a soft sweep.** Let `S` be a finite type, `O` a type with decidable
equality, `α` a type, `origin : S → O` and `allele : O → α` the allele that each mutation event
creates. If
sequences `s t : S` satisfy `allele (origin s) ≠ allele (origin t)`, then
`2 ≤ numOrigins origin`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results,
*Estimating Nₑ from the frequency of soft sweeps* (two-codon samples are certain soft sweeps). -/
theorem two_le_numOrigins_of_allele_ne {S O α : Type*} [Fintype S] [DecidableEq O]
    {origin : S → O} (allele : O → α) {s t : S} (h : allele (origin s) ≠ allele (origin t)) :
    2 ≤ numOrigins origin := by
  have hne : origin s ≠ origin t := fun e => h (by rw [e])
  have hsub : ({origin s, origin t} : Finset O) ⊆ univ.image origin := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
  calc 2 = ({origin s, origin t} : Finset O).card := (card_pair hne).symm
    _ ≤ numOrigins origin := card_le_card hsub

/-- **A polymorphic sample has at least two origins.** Let `S` be a finite type, `O` a type with
decidable equality, `origin : S → O` and `allele : O → Bool`, where `true` stands for allele `1`.
If the number `k` of `s : S` with `allele (origin s) = true` satisfies `0 < k` and
`k < Fintype.card S`, then `2 ≤ numOrigins origin`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results,
*Estimating Nₑ from the frequency of soft sweeps*. -/
theorem two_le_numOrigins_of_polymorphic {S O : Type*} [Fintype S] [DecidableEq O]
    {origin : S → O} (allele : O → Bool)
    (hpos : 0 < (univ.filter fun s => allele (origin s) = true).card)
    (hlt : (univ.filter fun s => allele (origin s) = true).card < Fintype.card S) :
    2 ≤ numOrigins origin := by
  obtain ⟨s, hs⟩ := card_pos.mp hpos
  obtain ⟨t, ht⟩ : ∃ t, allele (origin t) ≠ true := by
    by_contra hall
    push Not at hall
    have : (univ.filter fun s => allele (origin s) = true) = univ :=
      filter_true_of_mem fun t _ => hall t
    rw [this, card_univ] at hlt
    exact lt_irrefl _ hlt
  rw [mem_filter] at hs
  exact two_le_numOrigins_of_allele_ne allele (s := s) (t := t) (by rw [hs.2]; exact Ne.symm ht)

/-- **One allele is compatible with one origin and with two.** Let `S` be a finite type with
`2 ≤ Fintype.card S`, `α` a type and `c : α`. There are `origin : S → Fin 2` and
`allele : Fin 2 → α` with `numOrigins origin = 1` and `allele (origin s) = c` for every `s : S`,
and there are such maps with `numOrigins origin = 2` and `allele (origin s) = c` for every
`s : S`.

Source: Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results,
*Estimating Nₑ from the frequency of soft sweeps* (one-codon samples could be soft or hard). -/
theorem exists_numOrigins_eq_one_and_two {S α : Type*} [Fintype S] (hS : 2 ≤ Fintype.card S)
    (c : α) :
    (∃ (origin : S → Fin 2) (allele : Fin 2 → α),
        numOrigins origin = 1 ∧ ∀ s, allele (origin s) = c) ∧
      ∃ (origin : S → Fin 2) (allele : Fin 2 → α),
        numOrigins origin = 2 ∧ ∀ s, allele (origin s) = c := by
  classical
  obtain ⟨s₀, s₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card S)
  refine ⟨⟨fun _ => 0, fun _ => c, ?_, fun _ => rfl⟩, ⟨fun s => if s = s₀ then 0 else 1,
    fun _ => c, ?_, fun _ => rfl⟩⟩
  · have : (univ.image fun _ : S => (0 : Fin 2)) = {0} :=
      image_const ⟨s₀, mem_univ _⟩ 0
    simp only [numOrigins, this, card_singleton]
  · apply le_antisymm
    · calc numOrigins (fun s => if s = s₀ then (0 : Fin 2) else 1) ≤ Fintype.card (Fin 2) :=
            card_le_univ _
        _ = 2 := Fintype.card_fin 2
    · refine two_le_numOrigins_of_allele_ne id (s := s₀) (t := s₁) ?_
      simp [h01.symm]

end Domains.Biology.PopulationGenetics.SoftSweepMutationSupply
