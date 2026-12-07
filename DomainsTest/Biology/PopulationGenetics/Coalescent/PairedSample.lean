/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PairedSample
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Exact checks for paired-population sample counts -/

open Domains.Biology.PopulationGenetics.PairedSample MeasureTheory

noncomputable section

private def row (a b c d e f g : ℝ) : Pattern → ℝ
  | .p10 => a | .p01 => b | .p20 => c | .p02 => d | .p11 => e | .p21 => f | .p12 => g

private def times : ℕ → ℝ
  | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0

private def ancestorExample : ℕ → ℝ
  | 1 => 10 | 2 => 4 | 3 => 2 | _ => 0

-- Check the ancestor against the pinned uniform pair-joining process rather than exporting
-- a specialization of its existing block-count theorem as a second public result.
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS in
example (h : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i < 4) :
    variableSFS 2 4 h i = ∑ k ∈ Finset.Icc 2 4,
      (MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum.joinStep^[4 - k]
        (fun blocks => (blocks.count i : ℝ))) (List.replicate 4 1) * h k := by
  simp only [variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum.joinStep_iterate_count
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hi hi']
  rfl

-- Seven observations in each of the four Table 2 columns. Enumerating the subsets of four
-- slots gives the entries independently of the polynomial presentation.
example (u v : Bool) (p : Pattern) : conditional u v 3 5 1 2 ancestorExample p =
    (match u, v with
      | false, false => row 2 4 (19/3) (22/3) 0 0 0
      | false, true => row 2 (49/3) (31/6) (7/6) 0 (7/3) 0
      | true, false => row (37/3) 4 (7/6) (37/6) 0 0 (7/3)
      | true, true => row 11 15 (2/3) (2/3) (8/3) 1 1) p := by
  cases p <;> cases u <;> cases v <;> norm_num [row, conditional, daughter, ancestorExample,
    Pattern.counts, restriction, slotWays, Finset.sum_range_succ, Nat.choose]

-- All probabilities of the daughter choices are strictly between zero and one; labels differ.
example (p : Pattern) : holdingForm (1/3) (2/3) 3 5 1 2 times p =
    row (139/27) (322/27) (215/54) (161/54) (16/27) (34/27) (13/27) p := by
  cases p <;> norm_num [holdingForm, row, times]

-- Even fixing the fourth holding time does not make the unrestricted summary map injective.
-- Both summary vectors have positive times, strict interior survival probabilities and
-- conditional coalescence times strictly below the corresponding split times. This witness
-- concerns these summaries, not a realization theorem for demographic histories.
example : (1/2 : ℝ) ≠ 2/3 ∧ holdingForm (1/2) (1/2) 8 8 5 5 times =
    holdingForm (2/3) (2/3) (227/24) (227/24) (4/3) (4/3) (Function.update times 3 (1/4)) := by
  refine ⟨by norm_num, ?_⟩
  funext p
  cases p <;> norm_num [holdingForm, times, Function.update]

-- No survival: a daughter with zero conditional coalescence time has no external marks.
example : holdingForm 0 0 3 5 0 2 times .p10 = 0 := by norm_num [holdingForm]

-- Unit survival and no shared ancestral time. At finite rate the exact one-hit cell includes
-- its Poisson attenuation; the first-order line at rate one is not a probability.
private def point : Experiment Unit where
  left := ⟨⟨1, by constructor <;> norm_num⟩, 2, fun _ => 0, fun _ => by constructor <;> norm_num⟩
  right := ⟨⟨1, by constructor <;> norm_num⟩, 0, fun _ => 0, fun _ => by constructor <;> norm_num⟩
  T := fun _ _ => 0
  T_nonneg := by intros; rfl

example (μ : ℝ) : point.single (Measure.dirac ()) .p10 μ = 4*μ*Real.exp (-(4*μ)) := by
  suffices h : 2 * (2 * Real.exp (-(μ * (2 * 2)))) = 4 * Real.exp (-(μ * 4)) ∨ μ = 0 by
    simpa [Experiment.single, mix, point, oneMark, Experiment.total, exposure, Experiment.cell,
      conditional, Pattern.counts, daughter, (four_spectrum _).1, (four_spectrum _).2.1,
      (four_spectrum _).2.2, mul_comm, mul_left_comm, mul_assoc] using h
  left
  norm_num
  ring

example : holdingForm 1 1 2 0 0 0 (fun _ => 0) .p10 > 1 := by norm_num [holdingForm]

-- Give every multiple hit to p01. The only segregating single hit in the point tree is p10.
private noncomputable def toSecond : Scoring Unit where
  allocate := fun _ _ _ => PMF.pure (some .p01)
  measurable := by intros; exact measurable_const

/-- At zero rate the scored experiment is the point mass on its residual output, independently
of the daughter durations, genealogy and multiple-hit rule. -/
public theorem DomainsTest.PairedSample.observed_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Experiment Ω) (K : Scoring Ω)
    (q : Option Pattern) : e.observed P K 0 q = if q = none then 1 else 0 := by
  cases q <;> simp [Experiment.observed, Experiment.scoreMass, mix, multiple]
  ring

private lemma regularPoint : point.Regular (Measure.dirac ()) := by
  constructor <;> intros <;> dsimp [point] <;> fun_prop

private lemma pointScore (q : Option Pattern) :
    point.scoreMass toSecond 1 true true () q =
      (if q = none then Real.exp (-4) else 0) +
      (if q = some .p10 then 4 * Real.exp (-4) else 0) +
      (if q = some .p01 then multiple 4 else 0) := by
  have hu : (Finset.univ : Finset Pattern) = {.p10, .p01, .p20, .p02, .p11, .p21, .p12} := rfl
  cases q with
  | none =>
    norm_num [Experiment.scoreMass, Experiment.singleLength, Experiment.cell, Experiment.total,
      point, toSecond, PMF.pure_apply, conditional, exposure, daughter, Pattern.counts, hu,
      (four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  | some p =>
    cases p <;> norm_num [Experiment.scoreMass, Experiment.singleLength, Experiment.cell,
      Experiment.total, point, toSecond, PMF.pure_apply, conditional, exposure, daughter,
      Pattern.counts, (four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]

-- This one rate-one law has a nonzero single-hit cell, a different multiple-hit cell and
-- a residual consisting solely of zero hits. No multiple-hit mass is counted twice.
example (q : Option Pattern) : point.observed (Measure.dirac ()) toSecond 1 q =
    (if q = none then Real.exp (-4) else 0) + (if q = some .p10 then 4 * Real.exp (-4) else 0) +
    (if q = some .p01 then multiple 4 else 0) := by
  have hh := pointScore q
  simpa [Experiment.observed, mix, point] using hh

-- Two copies of the upper envelope are already impossible at rate one: the extra mass
-- for multiple hits is greater than one half, regardless of the scoring kernel.
example (K : Scoring Unit) : ¬ (∀ p, point.observed (Measure.dirac ()) K 1 (some p) =
    point.single (Measure.dirac ()) p 1 + point.multipleMass (Measure.dirac ()) 1) := by
  intro h
  have hpq := Experiment.observed_pair_le_one regularPoint K (μ := 1) (by norm_num)
    (p := some .p01) (q := some .p11) (by decide)
  rw [h, h] at hpq
  have hm : point.multipleMass (Measure.dirac ()) 1 = multiple 4 := by
    norm_num [Experiment.multipleMass, point, mix, Experiment.total, exposure]
  rw [hm] at hpq
  have hpos (p : Pattern) : 0 ≤ point.single (Measure.dirac ()) p 1 :=
    point.single_nonneg (Measure.dirac ()) (by norm_num) p
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hm' : 1/2 < multiple 4 := by
    rw [multiple, Real.exp_neg, ← div_eq_mul_inv]
    have hdiv : (1 + 4 : ℝ) / Real.exp 4 < 1/2 :=
      (div_lt_iff₀ (Real.exp_pos _)).2 (by linarith)
    linarith
  linarith [hpos .p01, hpos .p11]

-- Audit the public model and its results, including transitive proof dependencies.
#print axioms Pattern
#print axioms Pattern.counts
#print axioms Pattern.swap
#print axioms slotWays
#print axioms restriction
#print axioms daughter
#print axioms conditional
#print axioms mix
#print axioms spectrumForm
#print axioms mix_conditional
#print axioms holdingForm
#print axioms four_spectrum
#print axioms mix_holding
#print axioms holding_swap
#print axioms time_difference
#print axioms holding_shift
#print axioms Daughter
#print axioms Experiment
#print axioms exposure
#print axioms Experiment.total
#print axioms Experiment.cell
#print axioms Experiment.total_nonneg
#print axioms oneMark
#print axioms oneMark_slope
#print axioms Experiment.single
#print axioms Experiment.integrable_cell
#print axioms Experiment.mean_cell
#print axioms Experiment.single_slope
#print axioms Experiment.cell_nonneg
#print axioms Experiment.sum_cell_le
#print axioms Experiment.single_nonneg
#print axioms multiple
#print axioms multiple_quadratic
#print axioms multiple_slope
#print axioms Experiment.multipleMass
#print axioms Experiment.pattern_probability_firstOrder
#print axioms Experiment.split_contrast_limit
#print axioms instFintypePattern
#print axioms Scoring
#print axioms Experiment.Regular
#print axioms Experiment.singleLength
#print axioms Experiment.scoreMass
#print axioms Experiment.sum_scoreMass
#print axioms Experiment.scoreMass_nonneg
#print axioms Experiment.observed
#print axioms Experiment.observed_nonneg
#print axioms Experiment.sum_observed
#print axioms Experiment.observedPMF
#print axioms Experiment.observed_envelope
#print axioms Experiment.observed_firstOrder
#print axioms Experiment.observed_contrast_limit
#print axioms Experiment.observed_pair_le_one

#print axioms DomainsTest.PairedSample.observed_zero
