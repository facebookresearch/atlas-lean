/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Domains.Biology.CancerGenomics.PassengerMutationFraction
public import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth
public import MathlibExt.Probability.Distributions.BetaMoments
public import MathlibExt.Probability.Distributions.Hypergeometric
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Polynomial

/-!
# Site frequency spectrum of an exponentially growing population

Durrett studies neutral (passenger) mutations in a supercritical linear birth–death process:
cells divide at rate `b` and die at rate `d < b`, and every cell acquires new mutations at rate
`ν` per unit time, each at a new site (infinite sites). In the source's proofs, conditioned on
non-extinction, the cells whose families never die out form a Yule process (O'Connell 1993),
and a mutation that arises while this Yule process has `k + 1` individuals is eventually
carried by a fraction of the population with the law of `ξ₀ / (ξ₀ + ⋯ + ξ_k)` for independent
unit exponentials (`PassengerMutationFraction.conditionalFractionLaw 1 k`: the point mass at
`1` for `k = 0` and `Beta(1, k)` for `k ≥ 1`).

**The level model.** A level model with parameters `ν` and `γ` is: reals `0 ≤ ν` and `0 < γ`; a
measurable space `Ω` with a measure `μ`; measurable `ℕ`-valued counts `N k` (`k ∈ ℕ`, the
mutations that arise while the Yule process has `k + 1` individuals) with `∫⁻ N k dμ = ν / γ`;
and measurable real variables `R k i` (`k, i ∈ ℕ`, the eventual fraction carrying the `i`-th of
them) with law `conditionalFractionLaw 1 k`, with `N k` and `R k i` independent for all `k, i`.
These results are exact for it:

* `lintegral_tsum_levels`: for measurable counts `N k` and real variables `R k i` with `N k`
  independent of `R k i`, measurable `g k ≥ 0` and `∫⁻ g k (R k i) dμ = c k` for all `k, i`,
  `∫⁻ ∑_k ∑_{i < N k} g k (R k i) dμ = ∑_k (∫⁻ N k dμ) c k`.
* `hasSum_levelCount` (Eq. (24)): for `0 ≤ ν` and `0 < γ`, the shifted geometric weights
  `(ν / (ν + γ))^k γ / (ν + γ)` sum to `1` and have mean `ν / γ`.
* `conditionalFractionLaw_Ioi`: for `k ∈ ℕ` and `0 ≤ x < 1`, `conditionalFractionLaw 1 k` gives
  `(x, ∞)` the mass `(1 - x)^k`.
* `lintegral_levelSpectrum` (Theorem 1): for a level model and `0 < x < 1`, the expected number
  of pairs `(k, i)` with `i < N k` and `R k i > x` is `ν / (γ x)`.
* `integral_pow_mul_one_sub_pow` (Lemma 2.1): `∫_0^1 x^a (1 - x)^b dx = a! b! / (a + b + 1)!`
  for natural `a, b`.
* `tsum_lintegral_bernsteinPolynomial`, `lintegral_levelSampleSpectrum` (proof of Theorem 2): for
  natural `2 ≤ m < n`, the Bernstein polynomial `bernsteinPolynomial ℝ n m`, whose value at `r` is
  `C(n, m) r^m (1 - r)^(n - m)`, integrates against the level laws to a total of
  `n / (m (m - 1))`, so that for a level model
  `∫⁻ ∑_k ∑_{i < N k} C(n, m) R_{k,i}^m (1 - R_{k,i})^(n - m) dμ = n ν / (γ m (m - 1))`.
* `lintegral_bernsteinPolynomial_one`, `lintegral_levelSingletons` (Theorem 3): for natural
  `n ≥ 1` and `k`, the integral of `bernsteinPolynomial ℝ n 1` against
  `conditionalFractionLaw 1 (k + 1)` is `n (k + 1) / ((n + k + 1)(n + k))`; for a level model,
  natural `n ≥ 2` and `M`, the levels `k ≤ M` give
  `∫⁻ ∑_{k ≤ M} ∑_{i < N k} n R_{k,i} (1 - R_{k,i})^(n - 1) dμ = (ν / γ) singletonSum n M`, where
  `singletonSum n M = ∑_{k=1}^{M} n k / ((n + k)(n + k - 1))`.
* `singletonSum_eq`, `tendsto_singletonSum_div_log`: for natural `n ≥ 1` and `M`,
  `singletonSum n M = n (H_{n+M} - H_n) - (n - 1) + n (n - 1) / (n + M)` (`H` the harmonic
  numbers), and `singletonSum n M / (n log M) → 1` as `M → ∞`.
* `cumRate_expSize`, `le_firstCoalMean_expSize` (Section 3): for `0 < γ` and `0 < N`, the
  population size `N(s) = N e^{-γ s}` (`N * expGrowthSize γ s`, from
  `MathlibExt.Biology.PopulationGenetics.Coalescent.SFSGrowth`) has the cumulative coalescence
  intensity `cumRate N(·) t = ∫_0^t N(s)⁻¹ ds = (e^{γ t} - 1) / (N γ)` for every real `t`
  (by `SFSGrowth.cumRate_expGrowthSize`), which is `(N - 1) / (N γ) < 1 / γ` at
  `t = γ⁻¹ log N`; and for natural `n ≥ 2` in addition, the mean first-coalescence time
  `firstCoalMean N(·) n = ∫_0^∞ exp(-C(n, 2) cumRate N(·) s) ds` is at least
  `γ⁻¹ (log (2 N γ / (n (n - 1))) - 1)`.

**The process.** The cell tree is that of `BirthDeathTumourTree` (founders, lifetimes
`-ln U / (b + d)`, divisions when `V < b / (b + d)`) under `noiseLaw 0`; every potential cell
`c` also carries clock coordinates `U_{c,0}, U_{c,1}, …` uniform on `[0, 1]`, and its `j`-th
mutation time is `birthTime c + ∑_{l ≤ j} (-ln U_{c,l}) / ν` (`mutationTime`), counted when it
is at most the current time and before the end of the life of `c` (`MutatedBy`). The random
counts `aboveCount` (mutations carried by more than a fraction `x` of the cells) and
`sampleCount` (the sum over mutations of the hypergeometric probability
`ProbabilityTheory.hypergeometricReal` of `m` carriers among `n` cells drawn without
replacement), the persistence event `Persists` and the number `immortalCount` of cells with an
infinite line of descent are defined for this process.
`WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted` states Eq. (2) and Theorem 1 for it
through `immortalCount`, `aboveCount` and `Persists`, and Theorem 2 for `m = 1` for the coalescent
of Section 3.

## Conventions

The definitions are total. In `sampleCount`, `hypergeometricReal Z f n m` uses natural
subtraction, and it is `0` when `m > n` or `C(Z, n) = 0`. In `mutationTime` a clock coordinate
`U = 0` contributes `-ln 0 / ν = 0`, and for `ν = 0` every summand is `0`. Counts of infinitely
many mutations are `⊤` in `aboveCount` and `sampleCount`.

## References

* R. Durrett, *Population genetics of neutral mutations in exponentially growing cancer cell
  populations*, Ann. Appl. Probab. 23(1) (2013), 230–250, <https://doi.org/10.1214/11-AAP824>;
  arXiv:1302.2742, Section 1.1 (Theorems 1–3, Eqs. (1), (2), (5)), Section 2 (proofs of Theorems
  1–3, Eq. (24), Lemma 2.1 (Eq. (25)), evaluation of the constant), Section 3 (Theorem 8, the
  time change and Eq. (31)). Locators refer to the arXiv version.
* N. O'Connell, *Yule approximation for the skeleton of a branching process*, J. Appl. Probab.
  30 (1993), 725–729.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval

namespace Domains.Biology.CancerGenomics.GrowingPopulationSFS

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.PassengerMutationFraction (conditionalFractionLaw
  conditionalFractionLaw_eq_beta fractionLaw fractionLaw_tail fractionLaw_pure_birth_eq_beta
  isProbabilityMeasure_fractionLaw)
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate firstCoalMean
  firstCoalMean_eq_integral)
open MathlibExt.Biology.PopulationGenetics.Coalescent.SFSGrowth (expGrowthSize
  cumRate_expGrowthSize)

/-! ### Lemma 2.1 -/

/-- **Beta integral at integer exponents (Lemma 2.1).** For natural numbers `a` and `b`,
`∫_0^1 x^a (1 - x)^b dx = a! b! / (a + b + 1)!`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, Lemma 2.1
(Eq. (25)). -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero, Nat.factorial_zero, Nat.cast_one,
      add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    have h (x : ℝ) : x ^ a * (1 - x) ^ (b + 1) =
        x ^ a * (1 - x) ^ b - x ^ (a + 1) * (1 - x) ^ b := by ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ ↦
        x ^ a * (1 - x) ^ b).intervalIntegrable 0 1) ((by fun_prop : Continuous fun x : ℝ ↦
        x ^ (a + 1) * (1 - x) ^ b).intervalIntegrable 0 1), ih a, ih (a + 1),
      show a + 1 + b + 1 = (a + b + 1) + 1 by ring, show a + (b + 1) + 1 = (a + b + 1) + 1 by ring,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
    have h1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring

/-! ### The level model -/

private lemma bernsteinPolynomial_eval (n m : ℕ) (r : ℝ) :
    (bernsteinPolynomial ℝ n m).eval r = n.choose m * r ^ m * (1 - r) ^ (n - m) := by
  simp [bernsteinPolynomial]

private lemma measurable_ofReal_bernsteinPolynomial (n m : ℕ) :
    Measurable fun r : ℝ ↦ ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r) :=
  ENNReal.measurable_ofReal.comp (bernsteinPolynomial ℝ n m).continuous.measurable

private lemma lintegral_nat_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} (hN : Measurable N) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂μ = ∑' i : ℕ, μ {ω | i < N ω} := by
  have hs (i : ℕ) : MeasurableSet {ω | i < N ω} :=
    hN (MeasurableSet.of_discrete (s := {n : ℕ | i < n}))
  have h (ω : Ω) : (N ω : ℝ≥0∞) = ∑' i : ℕ, {ω | i < N ω}.indicator 1 ω := by
    rw [tsum_eq_sum (s := Finset.range (N ω)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi
      simp [Set.indicator_of_notMem (show ω ∉ {ω | i < N ω} from not_lt.mpr hi)]]
    rw [Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem
      (show ω ∈ {ω | i < N ω} from Finset.mem_range.mp hi) _]
    simp
  simp_rw [h]
  rw [lintegral_tsum fun i ↦ (measurable_one.indicator (hs i)).aemeasurable]
  exact tsum_congr fun i ↦ lintegral_indicator_one (hs i)

/-- **Level decomposition of an expected mutation count.** On a measurable space `Ω` with a
measure `μ`, let `N k` (`k ∈ ℕ`) be measurable `ℕ`-valued counts, `R k i` (`k, i ∈ ℕ`) measurable
real variables, `g k : ℝ → ℝ≥0∞` measurable functions and `c : ℕ → ℝ≥0∞`. If `N k` and `R k i`
are independent for all `k, i` and `∫⁻ g k (R k i) dμ = c k` for all `k, i`, then
`∫⁻ ∑_k ∑_{i < N k} g k (R k i) dμ = ∑_k (∫⁻ N k dμ) c k`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 1 (the expected count as a sum over the levels `[T_j, T_{j+1})`). -/
theorem lintegral_tsum_levels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ → Ω → ℕ} {R : ℕ → ℕ → Ω → ℝ} {g : ℕ → ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hN : ∀ k, Measurable (N k)) (hR : ∀ k i, Measurable (R k i)) (hg : ∀ k, Measurable (g k))
    (hind : ∀ k i, IndepFun (N k) (R k i) μ) (hc : ∀ k i, ∫⁻ ω, g k (R k i ω) ∂μ = c k) :
    ∫⁻ ω, ∑' k, ∑' i, (if i < N k ω then g k (R k i ω) else 0) ∂μ =
      ∑' k, (∫⁻ ω, (N k ω : ℝ≥0∞) ∂μ) * c k := by
  have hs (k i : ℕ) : MeasurableSet {ω | i < N k ω} :=
    hN k (MeasurableSet.of_discrete (s := {n : ℕ | i < n}))
  have hmeas (k i : ℕ) : Measurable fun ω ↦ if i < N k ω then g k (R k i ω) else 0 :=
    Measurable.ite (hs k i) ((hg k).comp (hR k i)) measurable_const
  have hprod (ω : Ω) : (∑' k, ∑' i, if i < N k ω then g k (R k i ω) else 0) =
      ∑' p : ℕ × ℕ, if p.2 < N p.1 ω then g p.1 (R p.1 p.2 ω) else 0 :=
    (tsum_prod (f := fun k i ↦ if i < N k ω then g k (R k i ω) else 0)).symm
  rw [lintegral_congr fun ω ↦ hprod ω, lintegral_tsum (f := fun (p : ℕ × ℕ) ω ↦
      if p.2 < N p.1 ω then g p.1 (R p.1 p.2 ω) else 0) fun p ↦ (hmeas p.1 p.2).aemeasurable,
    tsum_prod (f := fun k i ↦ ∫⁻ ω, (if i < N k ω then g k (R k i ω) else 0) ∂μ)]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_nat_eq_tsum (hN k), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  let φ : ℕ → ℝ≥0∞ := fun n ↦ if i < n then 1 else 0
  have hφ : Measurable φ := measurable_of_countable φ
  have hsplit : (fun ω ↦ if i < N k ω then g k (R k i ω) else 0) =
      fun ω ↦ φ (N k ω) * g k (R k i ω) := by
    ext ω
    by_cases h : i < N k ω <;> simp [φ, h]
  rw [hsplit, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (f := fun ω ↦ φ (N k ω)) (g := fun ω ↦ g k (R k i ω))
      (hφ.comp (hN k)).aemeasurable ((hg k).comp (hR k i)).aemeasurable
      ((hind k i).comp hφ (hg k)), hc k i]
  congr 1
  rw [← lintegral_indicator_one (hs k i)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : i < N k ω <;> simp [φ, h]

/-- **Mean of the number of mutations during one level (Eq. (24)).** For `0 ≤ ν` and `0 < γ`,
the weights `(ν / (ν + γ))^k γ / (ν + γ)`, `k = 0, 1, …` (the shifted geometric law with success
probability `γ / (ν + γ)`), sum to `1`, and `∑_k k (ν / (ν + γ))^k γ / (ν + γ) = ν / γ`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 1, Eq. (24) and the mean `ν / γ` after it. -/
theorem hasSum_levelCount {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 < γ) :
    HasSum (fun k : ℕ ↦ (ν / (ν + γ)) ^ k * (γ / (ν + γ))) 1 ∧
      HasSum (fun k : ℕ ↦ k * ((ν / (ν + γ)) ^ k * (γ / (ν + γ)))) (ν / γ) := by
  have hs : 0 < ν + γ := by linarith
  have hq0 : 0 ≤ ν / (ν + γ) := div_nonneg hν hs.le
  have hq1 : ν / (ν + γ) < 1 := (div_lt_one hs).mpr (by linarith)
  have h1 : 1 - ν / (ν + γ) = γ / (ν + γ) := by field_simp; ring
  constructor
  · convert (hasSum_geometric_of_lt_one hq0 hq1).mul_right (γ / (ν + γ)) using 1
    rw [h1, inv_mul_cancel₀ (div_pos hγ hs).ne']
  · have hn : ‖ν / (ν + γ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_right (γ / (ν + γ)) using 1
    · ext k
      ring
    · rw [h1]
      field_simp

/-- **Upper tail of a level fraction.** For `k ∈ ℕ` and `0 ≤ x < 1`, the law
`conditionalFractionLaw 1 k` of `ξ₀ / (ξ₀ + ⋯ + ξ_k)` (independent unit exponentials; the point
mass at `1` for `k = 0`) gives `(x, ∞)` the mass `(1 - x)^k`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 1 (`P(r_i > x) = (1 - x)^{j-1}` for the `j = k + 1` individuals of a level). -/
theorem conditionalFractionLaw_Ioi (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    conditionalFractionLaw 1 k (Set.Ioi x) = ENNReal.ofReal ((1 - x) ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [conditionalFractionLaw, Measure.dirac_apply' _ measurableSet_Ioi, hx.2]
  · rw [conditionalFractionLaw_eq_beta one_pos hk, ← fractionLaw_pure_birth_eq_beta hk]
    have := isProbabilityMeasure_fractionLaw k (show (0 : ℝ) ∈ Set.Icc 0 1 from
      ⟨le_rfl, zero_le_one⟩)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      fractionLaw_tail k ⟨le_rfl, zero_le_one⟩ hx]
    simp

/-- **Population site frequency spectrum of the level model (Theorem 1).** Let `0 ≤ ν`, `0 < γ`
and `0 < x < 1`. On a measurable space `Ω` with a measure `μ`, let `N k` (`k ∈ ℕ`) be measurable
`ℕ`-valued counts with `∫⁻ N k dμ = ν / γ`, and `R k i` (`k, i ∈ ℕ`) measurable real variables
with law `conditionalFractionLaw 1 k` under `μ`, with `N k` and `R k i` independent for all
`k, i`. Then the expected number `∫⁻ ∑_k ∑_{i < N k} 1{x < R k i} dμ` of pairs `(k, i)` with
`i < N k` and `R k i > x` is `ν / (γ x)`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 1
(`F(x) = ν / (γ x)`), and its proof in Section 2. -/
theorem lintegral_levelSpectrum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ → Ω → ℕ} {R : ℕ → ℕ → Ω → ℝ} {ν γ x : ℝ} (hν : 0 ≤ ν) (hγ : 0 < γ)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hN : ∀ k, Measurable (N k)) (hR : ∀ k i, Measurable (R k i))
    (hmean : ∀ k, ∫⁻ ω, (N k ω : ℝ≥0∞) ∂μ = ENNReal.ofReal (ν / γ))
    (hlaw : ∀ k i, HasLaw (R k i) (conditionalFractionLaw 1 k) μ)
    (hind : ∀ k i, IndepFun (N k) (R k i) μ) :
    ∫⁻ ω, ∑' k, ∑' i, (if i < N k ω then (Set.Ioi x).indicator 1 (R k i ω) else 0) ∂μ =
      ENNReal.ofReal (ν / (γ * x)) := by
  have hg (k : ℕ) : Measurable ((Set.Ioi x).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioi
  rw [lintegral_tsum_levels (c := fun k ↦ ENNReal.ofReal ((1 - x) ^ k)) hN hR hg hind
    fun k i ↦ by
      rw [(hlaw k i).lintegral_comp (hg k).aemeasurable,
        lintegral_indicator_one measurableSet_Ioi,
        conditionalFractionLaw_Ioi k ⟨hx₀.le, hx₁⟩]]
  simp_rw [hmean]
  rw [ENNReal.tsum_mul_left]
  have h1 : 0 ≤ 1 - x := by linarith
  simp_rw [ENNReal.ofReal_pow h1]
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1,
    sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hx₀,
    ← ENNReal.ofReal_mul (div_nonneg hν hγ.le)]
  congr 1
  field_simp

private lemma hasSum_succ_mul_geometric {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) ((1 - r) ^ 2)⁻¹ := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one h₀ h₁)
  convert h using 1
  · ext k
    ring
  · have : (1 - r) ≠ 0 := by linarith
    field_simp
    ring

private lemma factorial_identity {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (n.choose m : ℝ) * ((m - 2).factorial * (n - m).factorial / (m - 2 + (n - m) + 1).factorial) =
      n / (m * (m - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = j + l + 3 := ⟨n - j - 3, by omega⟩
  set C := (j + l + 3).choose (j + 2) with hC
  have hc := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ j + l + 3 by omega)
  rw [← hC, show j + l + 3 - (j + 2) = l + 1 by omega, show j + l + 3 = (j + l + 2) + 1 by omega,
    Nat.factorial_succ (j + l + 2), show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ (j + 1),
    Nat.factorial_succ j] at hc
  rw [show j + 2 - 2 = j by omega, show j + l + 3 - (j + 2) = l + 1 by omega,
    show j + (l + 1) + 1 = j + l + 2 by omega]
  have hc' : (C : ℝ) * ((j + 1 + 1) * ((j + 1) * j.factorial)) * (l + 1).factorial =
      (j + l + 2 + 1) * (j + l + 2).factorial := by exact_mod_cast hc
  have hf : ((j + l + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [show ((j : ℝ) + 2 - 1) = j + 1 by ring]
  field_simp
  linear_combination hc'

private lemma lintegral_conditionalFractionLaw_succ (k : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ r, f r ∂conditionalFractionLaw 1 (k + 1) =
      ∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal (((k : ℝ) + 1) * (1 - x) ^ k) * f x := by
  rw [conditionalFractionLaw_eq_beta one_pos k.succ_pos,
    ProbabilityTheory.betaMeasure_one_nat_eq_withDensity k.succ_pos,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp

/-- **Sum of the level sampling probabilities (proof of Theorem 2, `2 ≤ m < n`).** For natural
`m, n` with `2 ≤ m < n`, the sum over `k ∈ ℕ` of the integrals of the Bernstein polynomial
`bernsteinPolynomial ℝ n m`, whose value at `r` is `C(n, m) r^m (1 - r)^(n - m)`, against
`conditionalFractionLaw 1 k` is `n / (m (m - 1))`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 2 (sampling `n` individuals from the population spectrum of Theorem 1, with
Lemma 2.1). -/
theorem tsum_lintegral_bernsteinPolynomial {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    ∑' k, ∫⁻ r, ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r) ∂conditionalFractionLaw 1 k =
      ENNReal.ofReal (n / (m * (m - 1))) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ r, ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r)
      ∂conditionalFractionLaw 1 0 = 0 := by
    simp only [conditionalFractionLaw, ↓reduceIte, lintegral_dirac, bernsteinPolynomial_eval,
      sub_self]
    rw [zero_pow (by omega)]
    simp
  rw [h0, zero_add]
  let w : ℝ → ℝ := fun x ↦ (n.choose m : ℝ) * (x ^ (m - 2) * (1 - x) ^ (n - m))
  have hwc : Continuous w := by fun_prop
  have hsw := measurable_ofReal_bernsteinPolynomial n m
  simp_rw [lintegral_conditionalFractionLaw_succ _ hsw]
  rw [← lintegral_tsum (μ := volume.restrict (Set.Ioc 0 1))
    (f := fun (k : ℕ) x ↦ ENNReal.ofReal (((k : ℝ) + 1) * (1 - x) ^ k) *
      ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval x))
    fun k ↦ ((Measurable.ennreal_ofReal (by fun_prop)).mul hsw).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) * (1 - x) ^ k)) *
        ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval x) = ENNReal.ofReal (w x) := by
    intro x hx
    have h0 : 0 ≤ 1 - x := by linarith [hx.2]
    have h1 : 1 - x < 1 := by linarith [hx.1]
    have hs := hasSum_succ_mul_geometric h0 h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable, hs.tsum_eq,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    simp only [w, bernsteinPolynomial_eval, sub_sub_cancel, show j + 2 - 2 = j by omega]
    have : x ≠ 0 := hx.1.ne'
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
    ← ofReal_integral_eq_lintegral_ofReal (hwc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        have : 0 ≤ 1 - x := by linarith [hx.2]
        simp only [w]
        exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg this _))),
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [w]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
    factorial_identity hm hmn]

/-- **Expected sample spectrum of the level model, expectation form (proof of Theorem 2,
`2 ≤ m < n`).** Let `0 ≤ ν`, `0 < γ` and natural `m, n` with `2 ≤ m < n`. On a measurable space
`Ω` with a measure `μ`, let `N k` be measurable `ℕ`-valued counts with `∫⁻ N k dμ = ν / γ`, and
`R k i` measurable real variables with law `conditionalFractionLaw 1 k`, with `N k` and `R k i`
independent for all `k, i`. Then, with `bernsteinPolynomial ℝ n m` evaluated at `R k i`,
`∫⁻ ∑_k ∑_{i < N k} C(n, m) R_{k,i}^m (1 - R_{k,i})^(n - m) dμ = n ν / (γ m (m - 1))`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 2 (the value `n ν / (γ m (m - 1))` of Eq. (5), `2 ≤ m < n`). -/
theorem lintegral_levelSampleSpectrum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ → Ω → ℕ} {R : ℕ → ℕ → Ω → ℝ} {ν γ : ℝ} {n m : ℕ} (hν : 0 ≤ ν) (hγ : 0 < γ)
    (hm : 2 ≤ m) (hmn : m < n) (hN : ∀ k, Measurable (N k)) (hR : ∀ k i, Measurable (R k i))
    (hmean : ∀ k, ∫⁻ ω, (N k ω : ℝ≥0∞) ∂μ = ENNReal.ofReal (ν / γ))
    (hlaw : ∀ k i, HasLaw (R k i) (conditionalFractionLaw 1 k) μ)
    (hind : ∀ k i, IndepFun (N k) (R k i) μ) :
    ∫⁻ ω, ∑' k, ∑' i,
        (if i < N k ω then ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval (R k i ω)) else 0)
        ∂μ =
      ENNReal.ofReal (n * ν / (γ * (m * (m - 1)))) := by
  have hg (k : ℕ) : Measurable fun r ↦ ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r) :=
    measurable_ofReal_bernsteinPolynomial n m
  rw [lintegral_tsum_levels (g := fun _ r ↦ ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r))
    (c := fun k ↦ ∫⁻ r, ENNReal.ofReal ((bernsteinPolynomial ℝ n m).eval r)
      ∂conditionalFractionLaw 1 k)
    hN hR hg hind fun k i ↦ (hlaw k i).lintegral_comp (hg k).aemeasurable]
  simp_rw [hmean]
  rw [ENNReal.tsum_mul_left, tsum_lintegral_bernsteinPolynomial hm hmn,
    ← ENNReal.ofReal_mul (div_nonneg hν hγ.le)]
  congr 1
  have : (m : ℝ) * (m - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  field_simp


/-! ### Theorem 3: singletons -/

/-- **Singleton probability at one level (Theorem 3).** For natural `n ≥ 1` and `k`, the integral
of the Bernstein polynomial `bernsteinPolynomial ℝ n 1`, whose value at `r` is
`n r (1 - r)^(n - 1)`, against `conditionalFractionLaw 1 (k + 1)` is
`n (k + 1) / ((n + k + 1)(n + k))`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of
Theorem 3 (a mutation of a level with `k + 1` break points is carried by exactly one of `n`
sample points with probability `n / (n + k + 1) · (k + 1) / (n + k)`). -/
theorem lintegral_bernsteinPolynomial_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫⁻ r, ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval r) ∂conditionalFractionLaw 1 (k + 1) =
      ENNReal.ofReal (n * (k + 1) / ((n + k + 1) * (n + k))) := by
  rw [lintegral_conditionalFractionLaw_succ k
    (f := fun r ↦ ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval r))
    (measurable_ofReal_bernsteinPolynomial n 1)]
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  let w : ℝ → ℝ := fun x ↦ ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) * (x ^ 1 * (1 - x) ^ (p + k))
  have hwc : Continuous w := by fun_prop
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (((k : ℝ) + 1) * (1 - x) ^ k) *
      ENNReal.ofReal ((bernsteinPolynomial ℝ (p + 1) 1).eval x) = ENNReal.ofReal (w x) := by
    intro x hx
    have h0 : 0 ≤ 1 - x := by linarith [hx.2]
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg h0 _))]
    congr 1
    simp only [w, bernsteinPolynomial_eval, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
    ← ofReal_integral_eq_lintegral_ofReal (hwc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        have : 0 ≤ 1 - x := by linarith [hx.2]
        simp only [w]
        exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg this _))),
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [w]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
    show 1 + (p + k) + 1 = (p + k + 1) + 1 by ring, Nat.factorial_succ (p + k + 1),
    Nat.factorial_succ (p + k)]
  have hf : ((p + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  congr 1
  push_cast
  field_simp
  ring

/-- **Truncated singleton sum.** For natural `n` and `M`,
`singletonSum n M = ∑_{k=1}^{M} n k / ((n + k)(n + k - 1))` (real division, `0` when
`n + k - 1 = 0`). -/
noncomputable def singletonSum (n M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, (n * k : ℝ) / ((n + k) * (n + k - 1))

/-- **Expected singletons of the level model up to a level (Theorem 3).** Let `0 ≤ ν`, `0 < γ`
and natural `n ≥ 2` and `M`. On a measurable space `Ω` with a measure `μ`, let `N k` be measurable
`ℕ`-valued counts with `∫⁻ N k dμ = ν / γ`, and `R k i` measurable real variables with law
`conditionalFractionLaw 1 k`, with `N k` and `R k i` independent for all `k, i`. Then the expected
number of mutations of the levels `k ≤ M` carried by exactly one of `n` sample points, with
`bernsteinPolynomial ℝ n 1` evaluated at `R k i`,
`∫⁻ ∑_{k ≤ M} ∑_{i < N k} n R_{k,i} (1 - R_{k,i})^(n - 1) dμ`, is `(ν / γ) singletonSum n M`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 3
(with `M = N γ`), and its proof in Section 2. -/
theorem lintegral_levelSingletons {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ → Ω → ℕ} {R : ℕ → ℕ → Ω → ℝ} {ν γ : ℝ} {n : ℕ} (hν : 0 ≤ ν) (hγ : 0 < γ)
    (hn : 2 ≤ n) (M : ℕ) (hN : ∀ k, Measurable (N k)) (hR : ∀ k i, Measurable (R k i))
    (hmean : ∀ k, ∫⁻ ω, (N k ω : ℝ≥0∞) ∂μ = ENNReal.ofReal (ν / γ))
    (hlaw : ∀ k i, HasLaw (R k i) (conditionalFractionLaw 1 k) μ)
    (hind : ∀ k i, IndepFun (N k) (R k i) μ) :
    ∫⁻ ω, ∑' k, ∑' i, (if i < N k ω then
        (if k ≤ M then ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval (R k i ω)) else 0)
        else 0) ∂μ =
      ENNReal.ofReal (ν / γ * singletonSum n M) := by
  have hsw := measurable_ofReal_bernsteinPolynomial n 1
  have hg (k : ℕ) : Measurable fun r ↦
      if k ≤ M then ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval r) else 0 := by
    split_ifs
    · exact hsw
    · exact measurable_const
  let c : ℕ → ℝ≥0∞ := fun k ↦ if k ∈ Finset.Icc 1 M then
    ENNReal.ofReal ((n * k : ℝ) / ((n + k) * (n + k - 1))) else 0
  have hc (k i : ℕ) : ∫⁻ ω, (if k ≤ M then
      ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval (R k i ω)) else 0) ∂μ = c k := by
    rw [(hlaw k i).lintegral_comp (f := fun r ↦
      if k ≤ M then ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval r) else 0)
      (hg k).aemeasurable]
    by_cases hkM : k ≤ M
    · rcases k with _ | k
      · have h0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
        simp only [hkM, c, h0, ↓reduceIte, conditionalFractionLaw, lintegral_dirac,
          bernsteinPolynomial_eval, sub_self]
        rw [zero_pow (by omega)]
        simp
      · have h1 : k + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, hkM⟩
        simp only [hkM, c, h1, ↓reduceIte]
        rw [lintegral_bernsteinPolynomial_one (by omega) k]
        congr 1
        push_cast
        ring_nf
    · have h1 : k ∉ Finset.Icc 1 M := fun h ↦ hkM (Finset.mem_Icc.mp h).2
      simp only [hkM, c, h1, ↓reduceIte, lintegral_zero]
  rw [lintegral_tsum_levels (g := fun k r ↦
      if k ≤ M then ENNReal.ofReal ((bernsteinPolynomial ℝ n 1).eval r) else 0) hN hR hg hind hc]
  simp_rw [hmean]
  have hnn : ∀ k ∈ Finset.Icc 1 M, (0 : ℝ) ≤ (n * k : ℝ) / ((n + k) * (n + k - 1)) := by
    intro k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    linarith
  rw [ENNReal.tsum_mul_left, tsum_eq_sum (s := Finset.Icc 1 M) fun k hk ↦ by
      simp only [c, hk, ↓reduceIte],
    Finset.sum_congr rfl fun k hk ↦ (show c k =
      ENNReal.ofReal ((n * k : ℝ) / ((n + k) * (n + k - 1))) by simp only [c, hk, ↓reduceIte]),
    ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (div_nonneg hν hγ.le), singletonSum]

/-- **Closed form of the truncated singleton sum.** For natural `n ≥ 1` and `M`,
`singletonSum n M = n (H_{n+M} - H_n) - (n - 1) + n (n - 1) / (n + M)`, where `H_j` is the
`j`-th harmonic number (`harmonic`).

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, "Evaluating the
constant" (with `M = N γ`). -/
theorem singletonSum_eq {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    singletonSum n M =
      n * ((harmonic (n + M) : ℝ) - harmonic n) - (n - 1) + n * (n - 1) / (n + M) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction M with
  | zero =>
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [singletonSum, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero,
      sub_self, mul_zero, zero_sub, Nat.cast_zero]
    field_simp
    ring
  | succ M ih =>
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rw [singletonSum, Finset.sum_Icc_succ_top (by omega), ← singletonSum, ih,
      show n + (M + 1) = (n + M) + 1 by ring, harmonic_succ]
    push_cast
    have h1 : (n : ℝ) + M ≠ 0 := by linarith
    have h2 : (n : ℝ) + (M + 1) ≠ 0 := by linarith
    rw [show (n : ℝ) + (M + 1) - 1 = n + M by ring]
    field_simp
    ring

/-- **Singleton sum grows like `n log M` (Theorem 3).** For natural `n ≥ 1`,
`singletonSum n M / (n log M) → 1` as `M → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, after
Theorem 3 (`∼ (n ν / γ) log (N γ)` as `N → ∞`), and Section 2, "Evaluating the constant". -/
theorem tendsto_singletonSum_div_log {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦ singletonSum n M / (n * Real.log M)) atTop (𝓝 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hadd : Tendsto (fun M : ℕ ↦ n + M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ Nat.le_add_left M n) tendsto_id
  have hH : Tendsto (fun M : ℕ ↦ (harmonic (n + M) : ℝ) - Real.log ((n + M : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log.comp hadd
  have hL : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + n) - Real.log M) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log n).comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun M : ℕ ↦ (n : ℝ) * (n - 1) / (n + M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hE : Tendsto (fun M : ℕ ↦ singletonSum n M - n * Real.log M) atTop
      (𝓝 (n * Real.eulerMascheroniConstant + n * 0 - n * harmonic n - (n - 1) + 0)) := by
    have := ((((hH.const_mul (n : ℝ)).add (hL.const_mul (n : ℝ))).sub_const
      (n * (harmonic n : ℝ))).sub_const ((n : ℝ) - 1)).add hR
    refine this.congr fun M ↦ ?_
    rw [singletonSum_eq hn M]
    push_cast
    ring_nf
  have hlog : Tendsto (fun M : ℕ ↦ (n : ℝ) * Real.log M) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hn0
  have h0 := hE.div_atTop hlog
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hlogpos : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have : (n : ℝ) * Real.log M ≠ 0 := by positivity
  field_simp
  ring

/-! ### Section 3: the time change for an exponentially declining size -/

/-- **Time change for an exponentially declining population size (Section 3).** For `0 < γ` and
`0 < N`, the population size `N(s) = N e^{-γ s}` (`N * expGrowthSize γ s`) has the cumulative
coalescence intensity `cumRate N(·) t = ∫_0^t N(s)⁻¹ ds = (e^{γ t} - 1) / (N γ)` for every real
`t`; at `t = γ⁻¹ log N` this is `(N - 1) / (N γ)`, and `(N - 1) / (N γ) < 1 / γ`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 3, after
Theorem 8 (the interval `[0, γ⁻¹ log N)` is mapped to an interval of length
`(N - 1) / (N γ) < 1 / γ`). -/
theorem cumRate_expSize {γ N : ℝ} (hγ : 0 < γ) (hN : 0 < N) :
    (∀ t, cumRate (fun s ↦ N * expGrowthSize γ s) t = (Real.exp (γ * t) - 1) / (N * γ)) ∧
      cumRate (fun s ↦ N * expGrowthSize γ s) (Real.log N / γ) = (N - 1) / (N * γ) ∧
      (N - 1) / (N * γ) < 1 / γ := by
  have hint (t : ℝ) : cumRate (fun s ↦ N * expGrowthSize γ s) t =
      (Real.exp (γ * t) - 1) / (N * γ) := by
    have h : cumRate (fun s ↦ N * expGrowthSize γ s) t =
        N⁻¹ * cumRate (expGrowthSize γ) t := by
      simp only [cumRate, mul_inv]
      exact intervalIntegral.integral_const_mul _ _
    rw [h, cumRate_expGrowthSize hγ.ne' t]
    field_simp
  refine ⟨hint, ?_, ?_⟩
  · rw [hint, mul_div_cancel₀ _ hγ.ne', Real.exp_log hN]
  · rw [div_lt_div_iff₀ (by positivity) hγ]
    nlinarith

private lemma le_integral_exp_neg_mul {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    (Real.log c⁻¹ - 1) / γ ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * (Real.exp (γ * t) - 1))) := by
  set f : ℝ → ℝ := fun t ↦ Real.exp (-(c * (Real.exp (γ * t) - 1))) with hf
  have hf0 (t : ℝ) : 0 ≤ f t := (Real.exp_pos _).le
  have hfc : Continuous f := by fun_prop
  have hint : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (mul_pos hc hγ))
      hfc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    apply Real.exp_le_exp.mpr
    have := Real.add_one_le_exp (γ * t)
    nlinarith
  by_cases hle : Real.log c⁻¹ ≤ 1
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le).trans
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hf0 t)
  push Not at hle
  set u := Real.log c⁻¹ / γ with hu
  have hu0 : 0 < u := div_pos (by linarith) hγ
  have hexp : Real.exp (γ * u) = c⁻¹ := by
    rw [hu, mul_div_cancel₀ _ hγ.ne', Real.exp_log (inv_pos.mpr hc)]
  let F : ℝ → ℝ := fun t ↦ t - c * (Real.exp (γ * t) / γ - t)
  have hF (t : ℝ) : HasDerivAt F (1 - c * (Real.exp (γ * t) - 1)) t := by
    have e := ((hasDerivAt_id' t).const_mul γ).exp
    have h := (hasDerivAt_id' t).sub (((e.div_const γ).sub (hasDerivAt_id' t)).const_mul c)
    convert h using 1
    field_simp
  have hlow : ∫ t in (0 : ℝ)..u, (1 - c * (Real.exp (γ * t) - 1)) =
      u - c * (c⁻¹ / γ - u) - c * (-(1 / γ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - c * (Real.exp (γ * t) - 1)).intervalIntegrable ..)]
    simp only [F, hexp, mul_zero, Real.exp_zero]
    ring
  calc (Real.log c⁻¹ - 1) / γ ≤ ∫ t in (0 : ℝ)..u, (1 - c * (Real.exp (γ * t) - 1)) := by
        have e1 : (Real.log c⁻¹ - 1) / γ = u - 1 / γ := by
          rw [hu]
          field_simp
        have e2 : u - c * (c⁻¹ / γ - u) - c * (-(1 / γ)) = u - 1 / γ + c * u + c / γ := by
          field_simp
          ring
        rw [hlow, e1, e2]
        have : 0 ≤ c * u := by positivity
        have : 0 ≤ c / γ := by positivity
        linarith
    _ ≤ ∫ t in (0 : ℝ)..u, f t := by
        refine intervalIntegral.integral_mono_on hu0.le ((by fun_prop : Continuous fun t : ℝ ↦
          1 - c * (Real.exp (γ * t) - 1)).intervalIntegrable ..) (hfc.intervalIntegrable ..)
          fun t _ ↦ ?_
        have := Real.add_one_le_exp (-(c * (Real.exp (γ * t) - 1)))
        simp only [hf]
        linarith
    _ = ∫ t in Set.Ioc 0 u, f t := intervalIntegral.integral_of_le hu0.le
    _ ≤ ∫ t in Set.Ioi 0, f t :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hf0 t)
          (ae_of_all _ fun t ht ↦ Set.Ioc_subset_Ioi_self ht)

/-- **Lower bound on the mean first coalescence time (Eq. (31)).** For `0 < γ`, `0 < N` and
natural `n ≥ 2`, the mean first-coalescence time of `n` lineages under the population size
`N(s) = N e^{-γ s}`, `firstCoalMean N(·) n = ∫_0^∞ exp(-C(n, 2) cumRate N(·) s) ds`, satisfies
`γ⁻¹ (log (2 N γ / (n (n - 1))) - 1) ≤ firstCoalMean N(·) n`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 3, Eq. (31) (the
integrand is the tail `P(T_n > t) = exp(-(n (n - 1) / (2 N γ)) (e^{γ t} - 1))` of the first
coalescence time, read from Eq. (29)). -/
theorem le_firstCoalMean_expSize {γ N : ℝ} {n : ℕ} (hγ : 0 < γ) (hN : 0 < N) (hn : 2 ≤ n) :
    (Real.log (2 * N * γ / (n * (n - 1))) - 1) / γ ≤
      firstCoalMean (fun s ↦ N * expGrowthSize γ s) n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) * (n - 1) / (2 * N * γ) := by
    apply div_pos (by nlinarith) (by positivity)
  have h := le_integral_exp_neg_mul hγ hc
  rw [inv_div] at h
  rw [firstCoalMean_eq_integral]
  refine h.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
  rw [(cumRate_expSize hγ hN).1 s, Nat.cast_choose_two]
  congr 1
  field_simp

/-! ### The birth–death process with neutral mutations at a constant rate -/

/-- **Clock noise.** A coordinate in `[0, 1]` for every pair `(c, j)` of a potential cell `c`
and an index `j ∈ ℕ`. -/
abbrev ClockNoise := Cell × ℕ → I

/-- **Mutation noise.** The pair of a cell-tree noise of `BirthDeathTumourTree` and a clock
noise. -/
abbrev MutationNoise := Noise × ClockNoise

/-- **Law of the mutation noise.** The product of `noiseLaw 0` (whose numbers of mutations at
birth have law `Poisson(0)`) on the cell-tree noise and `Measure.infinitePi` of the uniform law
on `[0, 1]` over the pairs `(c, j)` on the clock noise. -/
noncomputable def mutationNoiseLaw : Measure MutationNoise :=
  (noiseLaw 0).prod (Measure.infinitePi fun _ : Cell × ℕ ↦ (volume : Measure I))

instance : IsProbabilityMeasure mutationNoiseLaw := by
  unfold mutationNoiseLaw
  infer_instance

/-- **Mutation times.** For the mutation rate `ν`, the `j`-th mutation time of the potential cell
`c` is `birthTime c + ∑_{l=0}^{j} (-ln U_{c,l}) / ν`, where `U_{c,l}` are the clock coordinates
of `c` (with `ln 0 = 0` and real division by `ν`). -/
noncomputable def mutationTime (b d ν : ℝ) (ω : MutationNoise) (c : Cell) (j : ℕ) : ℝ :=
  birthTime b d ω.1 c.1 c.2 + ∑ l ∈ Finset.range (j + 1), -Real.log (ω.2 (c, l) : ℝ) / ν

/-- **Mutations that have arisen by a time.** The pair `cj = (c, j)` has arisen by time `t` when
the potential cell `c` is born and `mutationTime c j` is at most `t` and less than
`birthTime c + lifetime c`. -/
def MutatedBy (N₀ : ℕ) (b d ν t : ℝ) (ω : MutationNoise) (cj : Cell × ℕ) : Prop :=
  IsBorn N₀ b d ω.1 cj.1.1 cj.1.2 ∧ mutationTime b d ν ω cj.1 cj.2 ≤ t ∧
    mutationTime b d ν ω cj.1 cj.2 < birthTime b d ω.1 cj.1.1 cj.1.2 + lifetime b d ω.1 cj.1

/-- **Mutations exceeding a frequency.** `aboveCount N₀ b d ν t x ω ∈ ℝ≥0∞` is the number of pairs
`(c, j)` with `MutatedBy N₀ b d ν t ω (c, j)` and `x Z(t) < familySize c`, where
`Z(t) = popSize N₀ b d t` and `familySize c` are evaluated at time `t` (`⊤` for infinitely many
pairs). -/
noncomputable def aboveCount (N₀ : ℕ) (b d ν t x : ℝ) (ω : MutationNoise) : ℝ≥0∞ :=
  ∑' cj : Cell × ℕ, {cj : Cell × ℕ | MutatedBy N₀ b d ν t ω cj ∧
    x * (popSize N₀ b d t ω.1 : ℝ) < familySize N₀ b d t ω.1 cj.1}.indicator 1 cj

/-- **Persistence.** The cell-tree noises for which some cell is alive at every time `t ≥ 0`. -/
def Persists (N₀ : ℕ) (b d : ℝ) : Set Noise :=
  {ω | ∀ t, 0 ≤ t → ω ∈ Survives N₀ b d t}

/-- **Cells with an infinite line of descent.** `immortalCount N₀ b d t ω` is the number of cells
`c` alive at time `t` such that for every `s ≥ t` some cell `c'` with `IsDescendant c c'` is
alive at time `s` (`0` if there are infinitely many). -/
noncomputable def immortalCount (N₀ : ℕ) (b d t : ℝ) (ω : Noise) : ℕ :=
  {c | IsAlive N₀ b d ω t c ∧
    ∀ s, t ≤ s → ∃ c', IsDescendant c c' ∧ IsAlive N₀ b d ω s c'}.ncard

/-- **Sample spectrum given the cell tree.** `sampleCount N₀ b d ν t n m ω ∈ ℝ≥0∞` is the sum,
over the pairs `(c, j)` with `MutatedBy N₀ b d ν t ω (c, j)`, of
`ENNReal.ofReal (hypergeometricReal Z(t) (familySize c) n m)`, the hypergeometric probability
`C(familySize c, m) C(Z(t) - familySize c, n - m) / C(Z(t), n)` (`0` for `m > n`) that exactly
`m` of `n` cells drawn without replacement from the `Z(t) = popSize N₀ b d t` cells alive at time
`t` descend from `c`, with `familySize c` evaluated at time `t`. -/
noncomputable def sampleCount (N₀ : ℕ) (b d ν t : ℝ) (n m : ℕ) (ω : MutationNoise) : ℝ≥0∞ :=
  ∑' cj : Cell × ℕ, {cj : Cell × ℕ | MutatedBy N₀ b d ν t ω cj}.indicator
    (fun cj ↦ ENNReal.ofReal (hypergeometricReal (popSize N₀ b d t ω.1)
      (familySize N₀ b d t ω.1 cj.1) n m)) cj

end Domains.Biology.CancerGenomics.GrowingPopulationSFS
