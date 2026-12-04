/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Order statistics of i.i.d. samples, the beta law and the order-statistic p-value

For a sample `x : Fin n → ℝ` and a `0`-based index `i : Fin n`, `orderStatistic x i`
(`MathlibExt.Probability.Statistics.Measurement`) is the `(i + 1)`-th smallest value of the sample,
counted with multiplicity. This file computes its law for mutually independent random variables
`X 0, …, X (n - 1)` with a common probability `p` of the event `X j ≤ x`:

`P(X₍ᵢ₊₁₎ ≤ x) = ∑_{l = i + 1}^{n} C(n, l) p^l (1 - p)^(n - l) = binomTail n (i + 1) p`.

For uniform variables on `[0, 1]` this is the distribution function of the beta law
`Beta(i + 1, n - i)`, so the `(i + 1)`-th order statistic has that law, and the order-statistic
p-value `orderStatisticPValue x i = binomTail n (i + 1) (orderStatistic x i)` is uniform on
`[0, 1]`.

## Main definitions

* `orderStatisticPValue x i`: the binomial upper tail `binomTail n (i + 1)` at the `(i + 1)`-th
  smallest value of `x`.

## Main results

* `measureReal_orderStatistic_le`: for mutually independent `X j` with `P(X j ≤ x) = p`, the
  `(i + 1)`-th smallest of them is at most `x` with probability `binomTail n (i + 1) p`.
* `betaMeasure_nat_eq_withDensity`: for natural numbers `a` and `b`, `Beta(a + 1, b + 1)` is
  Lebesgue measure on `(0, 1]` weighted by `(a + b + 1) C(a + b, a) x^a (1 - x)^b`.
* `betaMeasure_nat_real_Iic`: its distribution function at `x ∈ [0, 1]` is
  `binomTail (a + b + 1) (a + 1) x`.
* `hasLaw_orderStatistic_betaMeasure`: for mutually independent measurable `X j` uniform on
  `[0, 1]`, the `(i + 1)`-th smallest has law `Beta(i + 1, n - i)`.
* `measureReal_orderStatisticPValue_le`, `hasLaw_orderStatisticPValue`: under the same
  hypotheses, the order-statistic p-value is at most `u ∈ [0, 1]` with probability `u`, so it is
  uniform on `[0, 1]`.

## References

* M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional
  modules in protein–protein interaction networks: an integrated exact approach*,
  Bioinformatics 24 (2008), i223–i231, doi:10.1093/bioinformatics/btn161, Section 3.1.1.
* A. Adhikari and J. Pitman, *Probability for Data Science*, Chapter 17, Section 4
  "Beta Densities with Integer Parameters".
-/

@[expose] public section

open MeasureTheory Finset MathlibExt.Probability.Statistics.Measurement
open scoped ENNReal

namespace ProbabilityTheory

variable {n : ℕ}

/-- **Order-statistic p-value.** For a sample `p : Fin n → ℝ` and a `0`-based index `i : Fin n`,
the binomial upper tail `binomTail n (i + 1)` evaluated at the `(i + 1)`-th smallest value
`orderStatistic p i` (counted with multiplicity):
`∑_{l = i + 1}^{n} C(n, l) y^l (1 - y)^(n - l)` at `y = orderStatistic p i`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1
(aggregation of the P-values of a node by the distribution function of their ith order
statistic, Eq. (2)). -/
noncomputable def orderStatisticPValue (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  binomTail n ((i : ℕ) + 1) (orderStatistic p i)

/-- For a monotone sequence, `g i ≤ t` iff at least `i + 1` terms are at most `t`. -/
private theorem le_iff_succ_le_card_of_monotone {g : Fin n → ℝ} (hg : Monotone g) (i : Fin n)
    (t : ℝ) : g i ≤ t ↔ (i : ℕ) + 1 ≤ (univ.filter fun j => g j ≤ t).card := by
  constructor
  · intro h
    calc (i : ℕ) + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
      _ ≤ (univ.filter fun j => g j ≤ t).card := card_le_card fun j hj => by
          rw [mem_filter]
          exact ⟨mem_univ _, (hg (mem_Iic.1 hj)).trans h⟩
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : (univ.filter fun j => g j ≤ t) ⊆ Finset.Iio i := fun j hj => by
      rw [mem_filter] at hj
      rw [mem_Iio]
      by_contra hji
      push Not at hji
      exact absurd (hlt.trans_le (hg hji)) (not_lt.2 hj.2)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The weak-count criterion for `orderStatistic`. -/
private theorem orderStatistic_le_iff (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    orderStatistic x i ≤ t ↔ (i : ℕ) + 1 ≤ (univ.filter fun j => x j ≤ t).card := by
  have hcard : (univ.filter fun j => x j ≤ t).card =
      (univ.filter fun j => orderStatistic x j ≤ t).card :=
    card_equiv (Tuple.sort x).symm fun j => by
      simp only [mem_filter, mem_univ, true_and]
      simp only [orderStatistic, Equiv.apply_symm_apply]
  rw [hcard]
  exact le_iff_succ_le_card_of_monotone (monotone_orderStatistic x) i t

private theorem measurable_orderStatistic (i : Fin n) :
    Measurable fun x : Fin n → ℝ => orderStatistic x i := by
  refine measurable_of_Iic fun t => ?_
  have hm : Measurable fun x : Fin n → ℝ => (univ.filter fun j => x j ≤ t).card := by
    simp_rw [card_filter]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
  have hset : (fun x : Fin n → ℝ => orderStatistic x i) ⁻¹' Set.Iic t =
      (fun x : Fin n → ℝ => (univ.filter fun j => x j ≤ t).card) ⁻¹' Set.Ici ((i : ℕ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, orderStatistic_le_iff]
  rw [hset]
  exact hm measurableSet_Ici

private theorem orderStatistic_mem_Icc {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) : orderStatistic x i ∈ Set.Icc (0 : ℝ) 1 :=
  hx _

/-- **Distribution function of an order statistic.** Let `X 0, …, X (n - 1)` be mutually
independent measurable real random variables on a measure space `(Ω, μ)`, and let `x` and `p` be
reals with `μ {X j ≤ x} = p` for every `j`. Then for every `0`-based index `i`, the `(i + 1)`-th
smallest value `orderStatistic (X · ω) i` is at most `x` with probability

`μ {orderStatistic (X · ω) i ≤ x} = ∑_{l = i + 1}^{n} C(n, l) p^l (1 - p)^(n - l)`,

the binomial upper tail `binomTail n (i + 1) p`: the order statistic is at most `x` exactly when
at least `i + 1` of the variables are.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (law of the
ith smallest of n i.i.d. observations with distribution function F, Eq. (1)). -/
theorem measureReal_orderStatistic_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {x p : ℝ}
    (hp : ∀ j, μ.real {ω | X j ω ≤ x} = p) (i : Fin n) :
    μ.real {ω | orderStatistic (fun j => X j ω) i ≤ x} = binomTail n ((i : ℕ) + 1) p := by
  have hE : ∀ j, MeasurableSet {ω | X j ω ≤ x} := fun j =>
    measurableSet_le (hX j) measurable_const
  have hS : iIndepSet (fun j => {ω | X j ω ≤ x}) μ := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact hind.measure_inter_preimage_eq_mul s (sets := fun _ => Set.Iic x)
      (fun _ _ => measurableSet_Iic)
  rw [← hS.measureReal_le_ncard hE hp ((i : ℕ) + 1)]
  congr 1
  ext ω
  have hset : ({j | X j ω ≤ x} : Set (Fin n)) = ↑(univ.filter fun j => X j ω ≤ x) := by
    ext j
    simp
  simp only [Set.mem_ofPred_eq, orderStatistic_le_iff]
  rw [hset, Set.ncard_coe_finset]

/-- `1 / B(a + 1, b + 1) = (a + b + 1) C(a + b, a)` for natural numbers `a` and `b`. -/
private theorem one_div_beta_nat (a b : ℕ) :
    1 / beta ((a : ℝ) + 1) ((b : ℝ) + 1) =
      ((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) := by
  have h1 : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h2 : (((a + b + 1 : ℕ).factorial : ℕ) : ℝ) =
      ((a + b + 1 : ℕ) : ℝ) * ((a + b).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [beta, show ((a : ℝ) + 1) + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, h2,
    ← h1]
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Beta law with integer parameters as a density.** For natural numbers `a` and `b`, the beta
law `Beta(a + 1, b + 1)` is Lebesgue measure on `(0, 1]` weighted by
`(a + b + 1) C(a + b, a) x^a (1 - x)^b`, the integer form `(a + b + 1)! / (a! b!)` of the
normalizing constant `1 / B(a + 1, b + 1)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
B(a, b) density with its gamma-function constant); A. Adhikari and J. Pitman, *Probability for
Data Science*, Chapter 17, Section 4 "Beta Densities with Integer Parameters" (the beta density
with positive integer parameters `r`, `s` and constant `(r + s - 1)! / ((r - 1)! (s - 1)!)`). -/
theorem betaMeasure_nat_eq_withDensity (a b : ℕ) :
    betaMeasure ((a : ℝ) + 1) ((b : ℝ) + 1) = (volume.restrict (Set.Ioc 0 1)).withDensity
      (fun x => ENNReal.ofReal
        (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) * x ^ a * (1 - x) ^ b)) := by
  rw [betaMeasure, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
    ← withDensity_indicator measurableSet_Ioo]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2, one_div_beta_nat]
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  · simp [betaPDF, betaPDFReal, show ¬(0 < x ∧ x < 1) from hx]

/-- **Distribution function of a beta law with integer parameters.** For natural numbers `a` and
`b`, put `m = a + b + 1`. For every `x ∈ [0, 1]`,

`Beta(a + 1, b + 1)((-∞, x]) = ∑_{l = a + 1}^{m} C(m, l) x^l (1 - x)^(m - l)`,

the binomial upper tail `binomTail m (a + 1) x`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the
cumulative distribution function of B(i, n − i + 1) displayed after Eq. (2)). -/
theorem betaMeasure_nat_real_Iic (a b : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (betaMeasure ((a : ℝ) + 1) ((b : ℝ) + 1)).real (Set.Iic x) =
      binomTail (a + b + 1) (a + 1) x := by
  let f (t : ℝ) := ((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) * t ^ a * (1 - t) ^ b
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hd (t : ℝ) : HasDerivAt (binomTail (a + b + 1) (a + 1)) (f t) t := by
    have := hasDerivAt_binomTail (n := a + b + 1) (k := a + 1) (by omega) (by omega) t
    convert this using 1
    simp only [f, show a + b + 1 - 1 = a + b by omega, show a + 1 - 1 = a by omega,
      show a + b + 1 - (a + 1) = b by omega]
  have hf : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 x), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have h1 : 0 ≤ 1 - t := sub_nonneg.2 (ht.2.trans hx.2)
    have h0 : 0 ≤ t := ht.1.le
    dsimp [f]
    positivity
  rw [measureReal_def, betaMeasure_nat_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioc_of_le hx.2,
    ← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) hf, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf),
    ← intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable ..), binomTail_zero_right (by omega), sub_zero]

/-- The clamp `max 0 (min x 1)` lies in `[0, 1]`. -/
private theorem clamp_mem_Icc (x : ℝ) : max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The beta law with integer parameters sees `(-∞, x]` as `(-∞, max 0 (min x 1)]`. -/
private theorem betaMeasure_nat_real_Iic_clamp (a b : ℕ) (x : ℝ) :
    (betaMeasure ((a : ℝ) + 1) ((b : ℝ) + 1)).real (Set.Iic x) =
      binomTail (a + b + 1) (a + 1) (max 0 (min x 1)) := by
  have hset : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Iic (max 0 (min x 1)) ∩ Set.Ioc 0 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Or.inr ⟨h1, h3⟩, h2, h3⟩
    · rintro ⟨h1 | ⟨h1, -⟩, h2, h3⟩
      · exact absurd h1 (not_le.2 h2)
      · exact ⟨h1, h2, h3⟩
  rw [← betaMeasure_nat_real_Iic a b (clamp_mem_Icc x), measureReal_def, measureReal_def,
    betaMeasure_nat_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hset]

/-- The uniform law on `[0, 1]` gives `(-∞, x]` the mass `max 0 (min x 1)`. -/
private theorem uniform_real_Iic (x : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic x) = max 0 (min x 1) := by
  have hset : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [measureReal_restrict_apply measurableSet_Iic, hset, Real.volume_real_Icc, sub_zero,
    max_comm]

/-- **Order statistics of uniform variables have beta laws.** Let `X 0, …, X (n - 1)` be mutually
independent measurable real random variables on a measure space `(Ω, μ)`, each with the uniform
law `volume.restrict [0, 1]` on `[0, 1]`. Then for every `0`-based index `i`, the
`(i + 1)`-th smallest value `orderStatistic (X · ω) i` has the beta law `Beta(i + 1, n - i)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1, Eq. (2)
("X(i) ∼ B(i, n − i + 1)" for P-values uniform under the null hypothesis); A. Adhikari and
J. Pitman, *Probability for Data Science*, Chapter 17, Section 4 "Beta Densities with Integer
Parameters" (the kth order statistic of n i.i.d. uniform (0, 1) variables has the beta density
with parameters k and n − k + 1). -/
theorem hasLaw_orderStatistic_betaMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) :
    HasLaw (fun ω => orderStatistic (fun j => X j ω) i)
      (betaMeasure ((i : ℕ) + 1) ((n : ℝ) - (i : ℕ))) μ := by
  have := hind.isProbabilityMeasure
  have hm : Measurable fun ω => orderStatistic (fun j => X j ω) i :=
    (measurable_orderStatistic i).comp (measurable_pi_iff.2 hX)
  have hb : (n : ℝ) - (i : ℕ) = ((n - 1 - (i : ℕ) : ℕ) : ℝ) + 1 := by
    have h' : n - 1 - (i : ℕ) + (i : ℕ) + 1 = n := by omega
    have := congrArg (Nat.cast (R := ℝ)) h'
    push_cast at this
    linarith
  have hn : binomTail n ((i : ℕ) + 1) =
      binomTail ((i : ℕ) + (n - 1 - (i : ℕ)) + 1) ((i : ℕ) + 1) := by
    congr 1
    omega
  rw [hb]
  have := isProbabilityMeasureBeta (α := ((i : ℕ) : ℝ) + 1)
    (β := ((n - 1 - (i : ℕ) : ℕ) : ℝ) + 1) (by positivity) (by positivity)
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [← ofReal_measureReal, ← ofReal_measureReal, map_measureReal_apply hm measurableSet_Iic,
    betaMeasure_nat_real_Iic_clamp]
  congr 1
  have hp : ∀ j, μ.real {ω | X j ω ≤ x} = max 0 (min x 1) := fun j => by
    rw [← uniform_real_Iic x, ← hlaw j, map_measureReal_apply (hX j) measurableSet_Iic]
    rfl
  rw [show (fun ω => orderStatistic (fun j => X j ω) i) ⁻¹' Set.Iic x =
      {ω | orderStatistic (fun j => X j ω) i ≤ x} from rfl,
    measureReal_orderStatistic_le hX hind hp i, hn]

/-- **The order-statistic p-value is uniform: distribution function.** Let `X 0, …, X (n - 1)` be
mutually independent measurable real random variables on a measure space `(Ω, μ)`, each with the
uniform law `volume.restrict [0, 1]`. Then for every `0`-based index `i` and every `u ∈ [0, 1]`,

`μ {orderStatisticPValue (X · ω) i ≤ u} = u`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the
distribution function of the ith order statistic of the P-values, Eq. (2), turns them into "one
P-value of P-values"). -/
theorem measureReal_orderStatisticPValue_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ u} = u := by
  have hk : 1 ≤ (i : ℕ) + 1 := by omega
  have hkn : (i : ℕ) + 1 ≤ n := i.isLt
  have hmono : StrictMonoOn (binomTail n ((i : ℕ) + 1)) (Set.Icc 0 1) :=
    strictMonoOn_binomTail hk hkn
  obtain ⟨q, hq, hgq⟩ : ∃ q ∈ Set.Icc (0 : ℝ) 1, binomTail n ((i : ℕ) + 1) q = u := by
    have hsub : Set.Icc (binomTail n ((i : ℕ) + 1) 0) (binomTail n ((i : ℕ) + 1) 1) ⊆
        binomTail n ((i : ℕ) + 1) '' Set.Icc 0 1 :=
      intermediate_value_Icc (zero_le_one' ℝ) (continuous_binomTail n ((i : ℕ) + 1)).continuousOn
    rw [binomTail_zero_right hk, binomTail_one_right hkn] at hsub
    exact hsub hu
  have hae : ∀ᵐ ω ∂μ, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ y ∂(μ.map (X j)), y ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlaw j]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (hX j).aemeasurable h1
  have hset : {ω | orderStatisticPValue (fun j => X j ω) i ≤ u} =ᵐ[μ]
      {ω | orderStatistic (fun j => X j ω) i ≤ q} := by
    filter_upwards [hae] with ω hω
    change binomTail n ((i : ℕ) + 1) (orderStatistic (fun j => X j ω) i) ≤ u ↔ _
    rw [← hgq]
    exact hmono.le_iff_le (orderStatistic_mem_Icc hω i) hq
  have hp : ∀ j, μ.real {ω | X j ω ≤ q} = q := fun j => by
    change μ.real (X j ⁻¹' Set.Iic q) = q
    rw [← map_measureReal_apply (hX j) measurableSet_Iic, hlaw j, uniform_real_Iic,
      min_eq_left hq.2, max_eq_right hq.1]
  rw [measureReal_congr hset, measureReal_orderStatistic_le hX hind hp i, ← hgq]

/-- **The order-statistic p-value is uniform.** Let `X 0, …, X (n - 1)` be mutually independent
measurable real random variables on a measure space `(Ω, μ)`, each with the uniform law
`volume.restrict [0, 1]`. Then for every `0`-based index `i`, the order-statistic p-value
`orderStatisticPValue (X · ω) i` has the uniform law `volume.restrict [0, 1]`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the
aggregated "P-value of P-values" of a node, Eq. (2)). -/
theorem hasLaw_orderStatisticPValue {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) :
    HasLaw (fun ω => orderStatisticPValue (fun j => X j ω) i)
      (volume.restrict (Set.Icc 0 1)) μ := by
  have := hind.isProbabilityMeasure
  have hm : Measurable fun ω => orderStatisticPValue (fun j => X j ω) i :=
    (continuous_binomTail n _).measurable.comp
      ((measurable_orderStatistic i).comp (measurable_pi_iff.2 hX))
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun u => ?_⟩
  rw [← ofReal_measureReal, ← ofReal_measureReal, map_measureReal_apply hm measurableSet_Iic,
    uniform_real_Iic]
  congr 1
  change μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ u} = _
  rcases lt_or_ge u 0 with h0 | h0
  · rw [max_eq_left (min_le_of_left_le h0.le)]
    refine le_antisymm ?_ measureReal_nonneg
    calc μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ u}
        ≤ μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ 0} :=
          measureReal_mono fun ω (hω : _ ≤ u) => (show _ ≤ (0 : ℝ) from hω.trans h0.le)
      _ = 0 := measureReal_orderStatisticPValue_le hX hind hlaw i ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt u 1 with h1 | h1
  · rw [min_eq_left h1, max_eq_right h0]
    exact measureReal_orderStatisticPValue_le hX hind hlaw i ⟨h0, h1⟩
  · rw [min_eq_right h1.le, max_eq_right zero_le_one]
    refine le_antisymm measureReal_le_one ?_
    calc (1 : ℝ) = μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ 1} :=
          (measureReal_orderStatisticPValue_le hX hind hlaw i ⟨zero_le_one, le_rfl⟩).symm
      _ ≤ μ.real {ω | orderStatisticPValue (fun j => X j ω) i ≤ u} :=
          measureReal_mono fun ω (hω : _ ≤ (1 : ℝ)) => (show _ ≤ u from hω.trans h1.le)

end ProbabilityTheory
