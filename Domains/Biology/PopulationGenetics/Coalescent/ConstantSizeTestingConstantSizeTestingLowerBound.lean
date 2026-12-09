/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.Probability.HellingerDistance
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Testing two constant population sizes from coalescent trees

Kim, Mossel, Rácz and Ross, *Can one hear the shape of a population history?*,
Theoretical Population Biology 100 (2015), 26–38, Section 3.2, Theorem 3.2
(arXiv:1402.2424v2; doi:10.1016/j.tpb.2014.12.002).

The observations are the exact waiting times of `L` independent Kingman trees, not estimated
times or sequence reads, with law `sampleLaw n L N`
(`Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting`). There `N` is the size of
a haploid population, its number of gene copies, and time is measured in generations, so `k`
lineages coalesce at rate `(k.choose 2) / N`: the source's rate `1 / N` per pair of lineages.
The pairs that merge in a Kingman genealogy are chosen independently of the holding times and of
`N`. A common independent factor can therefore carry the ranked tree topologies (and any
independent randomization used by the decision rule).

This module proves `constantSize_testing_lowerBound` for `2 ≤ n`, `0 < L`, `0 < N`, and
`0 < η`, with an arbitrary common probability law `ρ`. Product exponential densities give
the Hellinger affinity, the Hellinger comparison bounds total variation, and Bernoulli's
inequality bounds the loss of affinity by the number of waiting times.
-/

@[expose] public section

open MeasureTheory
open Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
open MathlibExt.Probability.TotalVariationDistance

namespace Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTestingConstantSizeTestingLowerBound

open scoped ENNReal

open ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Probability.HellingerDistance
open MathlibExt.InformationTheory.MeasurePinsker

private noncomputable def treeDensity (n : ℕ) (N : ℝ) (t : (Icc 2 n : Finset ℕ) → ℝ) : ℝ≥0∞ :=
  ∏ k : (Icc 2 n : Finset ℕ), exponentialPDF (((k : ℕ).choose 2 : ℝ) / N) (t k)

private noncomputable def sampleDensity (n L : ℕ) (N : ℝ) (w : WaitingTimes n L) : ℝ≥0∞ :=
  ∏ i, treeDensity n N (w i)

private noncomputable def referenceLaw (n L : ℕ) : Measure (WaitingTimes n L) :=
  Measure.pi fun _ : Fin L => Measure.pi fun _ : (Icc 2 n : Finset ℕ) => (volume : Measure ℝ)

private lemma measurable_treeDensity (n : ℕ) (N : ℝ) : Measurable (treeDensity n N) := by
  unfold treeDensity
  exact Finset.measurable_prod _ fun k _ =>
    ((measurable_exponentialPDFReal _).ennreal_ofReal).comp (measurable_pi_apply k)

private lemma measurable_sampleDensity (n L : ℕ) (N : ℝ) : Measurable (sampleDensity n L N) := by
  unfold sampleDensity
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_treeDensity n N).comp (measurable_pi_apply i)

private lemma treeDensity_ne_top (n : ℕ) (N : ℝ) (t : (Icc 2 n : Finset ℕ) → ℝ) :
    treeDensity n N t ≠ ⊤ := by
  unfold treeDensity
  exact ENNReal.prod_ne_top fun k _ => ENNReal.ofReal_ne_top

private lemma sampleDensity_ne_top (n L : ℕ) (N : ℝ) (w : WaitingTimes n L) :
    sampleDensity n L N w ≠ ⊤ := by
  unfold sampleDensity
  exact ENNReal.prod_ne_top fun i _ => treeDensity_ne_top n N (w i)

private lemma treeLaw_eq (n : ℕ) (N : ℝ) (hN : 0 < N) :
    (piMeasure n).map (fun t k => N * t k) =
      Measure.pi fun k : (Icc 2 n : Finset ℕ) => expMeasure (((k : ℕ).choose 2 : ℝ) / N) := by
  have (k : (Icc 2 n : Finset ℕ)) :
      IsProbabilityMeasure ((expMeasure ((k : ℕ).choose 2 : ℝ)).map (fun x => N * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [piMeasure, Measure.pi_map_pi (f := fun _ (x : ℝ) => N * x) (fun _ => (by fun_prop))]
  congr 1
  funext k
  exact gammaMeasure_map_const_mul zero_lt_one (KingmanTimes.choose_two_pos k.2) hN

private lemma sampleLaw_density (n L : ℕ) (N : ℝ) (hN : 0 < N) :
    sampleLaw n L N = (referenceLaw n L).withDensity (sampleDensity n L N) := by
  have (k : (Icc 2 n : Finset ℕ)) :
      IsProbabilityMeasure ((volume : Measure ℝ).withDensity
        (exponentialPDF (((k : ℕ).choose 2 : ℝ) / N))) :=
    isProbabilityMeasure_expMeasure (div_pos (KingmanTimes.choose_two_pos k.2) hN)
  have ht : (piMeasure n).map (fun t k => N * t k) =
      (Measure.pi fun _ : (Icc 2 n : Finset ℕ) => (volume : Measure ℝ)).withDensity
        (treeDensity n N) := by
    rw [treeLaw_eq n N hN]
    exact Measure.pi_withDensity (μ := fun _ => (volume : Measure ℝ))
      (f := fun k : (Icc 2 n : Finset ℕ) => exponentialPDF (((k : ℕ).choose 2 : ℝ) / N))
      (fun k => (measurable_exponentialPDFReal _).ennreal_ofReal)
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : (Icc 2 n : Finset ℕ) => (volume : Measure ℝ)).withDensity
        (treeDensity n N)) := by
    rw [← ht]
    exact (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval (fun k => measurable_const.mul (measurable_pi_apply k))).aemeasurable).2
      inferInstance
  rw [sampleLaw, ht]
  exact Measure.pi_withDensity (fun _ => measurable_treeDensity n N)

private lemma exponential_affinity (r η x : ℝ) (hr : 0 < r) (hη : 0 < η) :
    Real.sqrt ((exponentialPDF r x).toReal) *
        Real.sqrt ((exponentialPDF (r / (1 + η)) x).toReal) =
      (2 * Real.sqrt (1 + η) / (2 + η)) *
        (exponentialPDF ((r + r / (1 + η)) / 2) x).toReal := by
  have hu : 0 < 1 + η := by linarith
  have hs : 0 < r / (1 + η) := div_pos hr hu
  have hm : 0 < (r + r / (1 + η)) / 2 := by positivity
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
      exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_mul hr.le, Real.sqrt_mul hs.le, ← Real.exp_half, ← Real.exp_half,
      Real.sqrt_div hr.le]
    have hfactor : Real.sqrt r * Real.exp (-(r * x) / 2) *
        (Real.sqrt r / Real.sqrt (1 + η) * Real.exp (-(r / (1 + η) * x) / 2)) =
        r / Real.sqrt (1 + η) * Real.exp (-(r * x) / 2) * Real.exp (-(r / (1 + η) * x) / 2) := by
      calc _ = (Real.sqrt r * Real.sqrt r) / Real.sqrt (1 + η) *
          Real.exp (-(r * x) / 2) * Real.exp (-(r / (1 + η) * x) / 2) := by ring
           _ = _ := by rw [Real.mul_self_sqrt hr.le]
    rw [hfactor]
    have he : -(r * x) / 2 + -(r / (1 + η) * x) / 2 =
        -((r + r / (1 + η)) / 2 * x) := by ring
    have hc : r / Real.sqrt (1 + η) =
        2 * Real.sqrt (1 + η) / (2 + η) * ((r + r / (1 + η)) / 2) := by
      have hq : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt hu.le
      have hq0 : Real.sqrt (1 + η) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
      field_simp
      nlinarith [hq]
    calc r / Real.sqrt (1 + η) * Real.exp (-(r * x) / 2) *
        Real.exp (-(r / (1 + η) * x) / 2) =
        (r / Real.sqrt (1 + η)) * Real.exp (-((r + r / (1 + η)) / 2 * x)) := by
          rw [mul_assoc, ← Real.exp_add, he]
      _ = _ := by rw [hc]; ring
  · simp only [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero,
      Real.sqrt_zero, mul_zero]

private lemma probability_density_integral {Ω : Type*} [MeasurableSpace Ω]
    (ζ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) (hft : ∀ x, f x ≠ ⊤)
    [IsProbabilityMeasure (ζ.withDensity f)] :
    Integrable (fun x => (f x).toReal) ζ ∧ (∫ x, (f x).toReal ∂ζ) = 1 := by
  have hm : (∫⁻ x, f x ∂ζ) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (measure_univ : ζ.withDensity f Set.univ = 1)
  refine ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable
    (by rw [hm]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_toReal hf.aemeasurable
    (Filter.Eventually.of_forall fun x => lt_top_iff_ne_top.2 (hft x)), hm]
  exact ENNReal.toReal_one

private lemma hellinger_sq_affinity {Ω : Type*} [MeasurableSpace Ω]
    (ζ : Measure Ω) [SigmaFinite ζ] (f g : Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hft : ∀ x, f x ≠ ⊤) (hgt : ∀ x, g x ≠ ⊤)
    [IsProbabilityMeasure (ζ.withDensity f)] [IsProbabilityMeasure (ζ.withDensity g)] :
    hellingerDist (ζ.withDensity f) (ζ.withDensity g) ^ 2 =
      1 - ∫ x, Real.sqrt ((f x).toReal) * Real.sqrt ((g x).toReal) ∂ζ := by
  obtain ⟨hfi, hfm⟩ := probability_density_integral ζ f hf hft
  obtain ⟨hgi, hgm⟩ := probability_density_integral ζ g hg hgt
  have hsum : Integrable (fun x => (f x).toReal + (g x).toReal) ζ := hfi.add hgi
  have hcross : Integrable (fun x => Real.sqrt ((f x).toReal) * Real.sqrt ((g x).toReal)) ζ :=
    hsum.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := f x)),
        Real.sq_sqrt (ENNReal.toReal_nonneg (a := g x)),
        sq_nonneg (Real.sqrt ((f x).toReal) - Real.sqrt ((g x).toReal))])
  rw [hellingerDist_withDensity hf hg
    (Filter.Eventually.of_forall hft) (Filter.Eventually.of_forall hgt),
    Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))]
  have hid (x : Ω) : (Real.sqrt ((f x).toReal) - Real.sqrt ((g x).toReal)) ^ 2 =
      (f x).toReal + (g x).toReal -
        2 * (Real.sqrt ((f x).toReal) * Real.sqrt ((g x).toReal)) := by
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := f x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := g x))]
  simp_rw [hid]
  rw [integral_sub hsum (hcross.const_mul 2), integral_add hfi hgi,
    integral_const_mul, hfm, hgm]
  ring

private lemma coordinate_affinity (r N η x : ℝ) (hr : 0 < r) (hN : 0 < N) (hη : 0 < η) :
    Real.sqrt ((exponentialPDF (r / N) x).toReal) *
        Real.sqrt ((exponentialPDF (r / ((1 + η) * N)) x).toReal) =
      (2 * Real.sqrt (1 + η) / (2 + η)) *
        (exponentialPDF (r / (2 * (1 + η) * N / (2 + η))) x).toReal := by
  have hu : 0 < 1 + η := by linarith
  have hd : 0 < 2 + η := by linarith
  have hslow : r / ((1 + η) * N) = (r / N) / (1 + η) := by
    field_simp
  have hmid : r / (2 * (1 + η) * N / (2 + η)) =
      (r / N + (r / N) / (1 + η)) / 2 := by
    field_simp
    ring
  rw [hslow, hmid]
  exact exponential_affinity (r / N) η x (div_pos hr hN) hη

private lemma tree_affinity (n : ℕ) (N η : ℝ) (_hn : 2 ≤ n) (hN : 0 < N) (hη : 0 < η)
    (t : (Icc 2 n : Finset ℕ) → ℝ) :
    Real.sqrt ((treeDensity n N t).toReal) *
        Real.sqrt ((treeDensity n ((1 + η) * N) t).toReal) =
      (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1) *
        (treeDensity n (2 * (1 + η) * N / (2 + η)) t).toReal := by
  unfold treeDensity
  simp_rw [ENNReal.toReal_prod, Real.sqrt_prod _ (fun _ _ => ENNReal.toReal_nonneg)]
  rw [← Finset.prod_mul_distrib]
  conv_lhs =>
    arg 2
    intro k
    rw [coordinate_affinity _ N η _ (KingmanTimes.choose_two_pos k.2) hN hη]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
  congr 2

private lemma sample_affinity (n L : ℕ) (N η : ℝ) (hn : 2 ≤ n) (hN : 0 < N) (hη : 0 < η)
    (w : WaitingTimes n L) :
    Real.sqrt ((sampleDensity n L N w).toReal) *
        Real.sqrt ((sampleDensity n L ((1 + η) * N) w).toReal) =
      ((2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ^ L *
        (sampleDensity n L (2 * (1 + η) * N / (2 + η)) w).toReal := by
  unfold sampleDensity
  simp_rw [ENNReal.toReal_prod, Real.sqrt_prod _ (fun _ _ => ENNReal.toReal_nonneg)]
  rw [← Finset.prod_mul_distrib]
  simp_rw [tree_affinity n N η hn hN hη]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sample_hellinger {T : Type*} [MeasurableSpace T]
    (ρ : Measure T) [IsProbabilityMeasure ρ] (n L : ℕ) (hn : 2 ≤ n)
    (N η : ℝ) (hN : 0 < N) (hη : 0 < η) :
    hellingerDist ((sampleLaw n L N).prod ρ)
        ((sampleLaw n L ((1 + η) * N)).prod ρ) ^ 2 =
      1 - ((2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ^ L := by
  let ζ := (referenceLaw n L).prod ρ
  have : SigmaFinite (referenceLaw n L) := by unfold referenceLaw; infer_instance
  have hd (R : ℝ) (hR : 0 < R) : (sampleLaw n L R).prod ρ =
      ζ.withDensity (fun z => sampleDensity n L R z.1) := by
    rw [sampleLaw_density n L R hR, prod_withDensity_left (measurable_sampleDensity n L R)]
  have hp (R : ℝ) (hR : 0 < R) :
      IsProbabilityMeasure (ζ.withDensity (fun z => sampleDensity n L R z.1)) := by
    rw [← hd R hR]
    infer_instance
  have hu : 0 < 1 + η := by linarith
  have hm : 0 < 2 * (1 + η) * N / (2 + η) := by positivity
  let hprobN := hp N hN
  let hprobM := hp ((1 + η) * N) (mul_pos hu hN)
  let hprobMid := hp (2 * (1 + η) * N / (2 + η)) hm
  rw [hd N hN, hd ((1 + η) * N) (mul_pos hu hN)]
  rw [hellinger_sq_affinity ζ (fun z => sampleDensity n L N z.1)
    (fun z => sampleDensity n L ((1 + η) * N) z.1)
    ((measurable_sampleDensity n L N).comp measurable_fst)
    ((measurable_sampleDensity n L ((1 + η) * N)).comp measurable_fst)
    (fun z => sampleDensity_ne_top n L N z.1)
    (fun z => sampleDensity_ne_top n L ((1 + η) * N) z.1)]
  simp_rw [sample_affinity n L N η hn hN hη]
  rw [integral_const_mul, (probability_density_integral ζ
    (fun z => sampleDensity n L (2 * (1 + η) * N / (2 + η)) z.1)
    ((measurable_sampleDensity n L (2 * (1 + η) * N / (2 + η))).comp measurable_fst)
    (fun z => sampleDensity_ne_top n L (2 * (1 + η) * N / (2 + η)) z.1)).2, mul_one]

private lemma scalar_bound (n L : ℕ) (η : ℝ) (hη : 0 < η) :
    2 * L * (1 - (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ≤
      (L : ℝ) * (n - 1 : ℕ) * η ^ 2 / 4 := by
  set t := Real.sqrt (1 + η)
  have ht : 1 ≤ t := by
    calc 1 = Real.sqrt 1 := by simp
         _ ≤ Real.sqrt (1 + η) := Real.sqrt_le_sqrt (by linarith)
  have ht2 : t ^ 2 = 1 + η := Real.sq_sqrt (by linarith)
  have hd : 0 < 2 + η := by linarith
  have he : η = t ^ 2 - 1 := by linarith
  have hid : 1 - 2 * t / (2 + η) = η ^ 2 / ((2 + η) * (t + 1) ^ 2) := by
    field_simp
    rw [he]
    ring
  have hden : 8 ≤ (2 + η) * (t + 1) ^ 2 := by
    have ht1 : 4 ≤ (t + 1) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hη.le (sq_nonneg (t + 1))]
  have hsingle : 1 - 2 * t / (2 + η) ≤ η ^ 2 / 8 := by
    rw [hid]
    exact div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) hden
  have ha : 0 ≤ 2 * t / (2 + η) := by positivity
  have hpow := one_add_mul_sub_le_pow (a := 2 * t / (2 + η)) (by linarith) (n - 1)
  have hlinear : 1 - (2 * t / (2 + η)) ^ (n - 1) ≤ (n - 1 : ℕ) * (η ^ 2 / 8) := by
    have hm := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg (n - 1) : (0 : ℝ) ≤ _)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hlinear (show (0 : ℝ) ≤ 2 * L by positivity)
  change 2 * L * (1 - (2 * t / (2 + η)) ^ (n - 1)) ≤ _
  nlinarith

/-- For constant haploid population sizes `N` and `(1 + η)N` with equal prior probabilities,
deciding for the second size on a measurable set `A` incurs the mean of the two
misclassification probabilities. It is at least `(1 - Υ)/2`, where `Υ` is the total variation
distance of the observation laws.
The squared distance is bounded first by the single-tree Hellinger-affinity expression
and then by `L (n - 1) η² / 4`. Thus a fixed advantage needs order `η⁻²` waiting times.
The independent observation with common law `ρ` may in particular encode the tree topologies.
Source: Kim, Mossel, Rácz and Ross, Theorem 3.2 and equations (3.1)–(3.2). -/
public theorem constantSize_testing_lowerBound {T : Type*} [MeasurableSpace T]
    (ρ : Measure T) [IsProbabilityMeasure ρ] (n L : ℕ) (hn : 2 ≤ n) (hL : 0 < L)
    (N η : ℝ) (hN : 0 < N) (hη : 0 < η) :
    let μ := (sampleLaw n L N).prod ρ
    let ν := (sampleLaw n L ((1 + η) * N)).prod ρ
    let Υ := totalVariationDist μ ν
    (∀ A : Set (WaitingTimes n L × T), MeasurableSet A →
      (1 - Υ) / 2 ≤ (μ.real A + ν.real Aᶜ) / 2) ∧
    Υ ^ 2 ≤ 2 * L * (1 - (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ∧
    2 * L * (1 - (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ≤
      (L : ℝ) * (n - 1 : ℕ) * η ^ 2 / 4
    := by
  dsimp only
  refine ⟨?_, ?_, scalar_bound n L η hη⟩
  · intro A hA
    have h := one_sub_totalVariationDist_le_add_compl
      (μ := (sampleLaw n L N).prod ρ) (ν := (sampleLaw n L ((1 + η) * N)).prod ρ) hA
    linarith
  · let μ := (sampleLaw n L N).prod ρ
    let ν := (sampleLaw n L ((1 + η) * N)).prod ρ
    let a := 2 * Real.sqrt (1 + η) / (2 + η)
    have htv : 0 ≤ totalVariationDist μ ν := totalVariationDist_nonneg
    have hdist := totalVariationDist_div_sqrt_two_le_hellingerDist μ ν
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))] at hdist
    have hhell : hellingerDist μ ν ^ 2 = 1 - (a ^ (n - 1)) ^ L :=
      sample_hellinger ρ n L hn N η hN hη
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hpow := one_add_mul_sub_le_pow (a := a ^ (n - 1))
      (by have := pow_nonneg ha (n - 1); linarith) L
    have hLr : (0 : ℝ) ≤ L := by exact_mod_cast hL.le
    have hs : totalVariationDist μ ν ^ 2 ≤ 2 * (1 - (a ^ (n - 1)) ^ L) := by
      calc totalVariationDist μ ν ^ 2 ≤ (hellingerDist μ ν * Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ htv hdist 2
           _ = 2 * hellingerDist μ ν ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            ring
           _ = _ := by rw [hhell]
    change totalVariationDist μ ν ^ 2 ≤ 2 * L * (1 - a ^ (n - 1))
    nlinarith


end Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTestingConstantSizeTestingLowerBound
