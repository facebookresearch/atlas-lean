/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-specific offspring with a shared recovery clock

In the branching approximation of `DegreeStructuredNextGenerationMatrixWanted`, a parent
has a single recovery time, not one independent recovery time per edge. To compute the
mean, condition on that time and take the marginal law of each marked edge. Linearity
then suffices even though the transmission indicators need not be independent.
-/

@[expose] public section

namespace WantedExt.Biology.DegreeStructuredNextGenerationMatrixWanted

open MeasureTheory ProbabilityTheory Matrix Set

/-- For rates $\tau$ and $\gamma$, the probability that an exponential transmission clock of rate
$\tau$ rings before an independent exponential recovery clock of rate $\gamma$. At zero
transmission rate, transmission never occurs. -/
noncomputable def edgeTransmissionProbability (τ γ : ℝ) : ℝ :=
  if 0 < τ then
    ((expMeasure τ).prod (expMeasure γ)).real {t | t.1 < t.2}
  else 0

/-- Mean degree-specific offspring of a newly infected node in the locally tree-like
early-epidemic branching approximation. Its `d - 1` available edges have independent
neighbour degrees with law `q` and exponential transmission clocks, all sharing one
exponential recovery clock. The edge through which it was infected is excluded. -/
noncomputable def expectedOffspring {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ℕ) (q : PMF ι) (τ γ : ℝ) (k : ι) : ℝ := by
  classical
  exact if hτ : 0 < τ then
    letI := isProbabilityMeasure_expMeasure hτ
    let μ := (expMeasure γ).prod
      (Measure.pi fun _ : Fin (d - 1) => q.toMeasure.prod (expMeasure τ))
    ∫ x, (∑ j : Fin (d - 1), if (x.2 j).1 = k ∧ (x.2 j).2 < x.1 then 1 else 0 : ℝ) ∂μ
  else 0

/-- The next-generation matrix, with offspring degree indexing rows and parent degree
indexing columns, defined by the branching model's expected offspring counts. -/
noncomputable def nextGenerationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (degree : ι → ℕ) (q : ι → PMF ι) (τ γ : ℝ) : Matrix ι ι ℝ :=
  fun k m => expectedOffspring (degree m) (q m) τ γ k

private theorem race (τ γ : ℝ) (ht : 0 < τ) (hg : 0 < γ) :
    ((expMeasure τ).prod (expMeasure γ)).real {t | t.1 < t.2} = τ / (τ + γ) := by
  let := isProbabilityMeasure_expMeasure ht
  let := isProbabilityMeasure_expMeasure hg
  have hs : MeasurableSet {t : ℝ × ℝ | t.1 < t.2} := measurableSet_lt measurable_fst measurable_snd
  have htail (x : ℝ) (hx : 0 ≤ x) : (expMeasure γ).real (Ioi x) = Real.exp (-(γ * x)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq hg, ite_eq_left hx]
    ring
  have density : Measurable (gammaPDF 1 τ) := by
    unfold gammaPDF gammaPDFReal
    apply Measurable.ennreal_ofReal
    apply Measurable.ite measurableSet_Ici
    · simp only [sub_self, Real.rpow_zero, mul_one]
      fun_prop
    · exact measurable_const
  calc
    _ = ∫ x, (expMeasure γ).real (Ioi x) ∂expMeasure τ := by
      rw [← integral_indicator_one hs]
      refine (integral_prod _ ?_).trans ?_
      · exact (integrable_const (1 : ℝ)).indicator hs
      apply integral_congr_ae
      filter_upwards with x
      exact integral_indicator_one (μ := expMeasure γ) (measurableSet_Ioi (a := x))
    _ = ∫ x, (Ici 0).indicator (fun s => τ * Real.exp (-(τ + γ) * s)) x := by
      rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul density
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos ht x)]
      by_cases hx : 0 ≤ x
      · rw [indicator_of_mem (mem_Ici.mpr hx), htail x hx]
        simp only [gammaPDFReal, ite_eq_left hx, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
          Real.rpow_zero, mul_one, mul_assoc, ← Real.exp_add]
        ring_nf
      · rw [indicator_of_notMem (mt mem_Ici.mp hx)]
        simp [gammaPDFReal, hx]
    _ = τ / (τ + γ) := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos ht hg))]
      rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- For nonnegative transmission and positive recovery, the probability of transmission
before recovery is `τ / (τ + γ)`, in the half-open interval `[0,1)`. -/
theorem edgeTransmissionProbability_eq {τ γ : ℝ} (ht : 0 ≤ τ) (hg : 0 < γ) :
    edgeTransmissionProbability τ γ = τ / (τ + γ) ∧ 0 ≤ τ / (τ + γ) ∧ τ / (τ + γ) < 1 := by
  have hd := add_pos_of_nonneg_of_pos ht hg
  refine ⟨?_, div_nonneg ht hd.le, (div_lt_one hd).mpr (lt_add_of_pos_right _ hg)⟩
  rcases ht.eq_or_lt with h | h
  · simp [edgeTransmissionProbability, ← h]
  · exact (ite_eq_left h).trans (race τ γ h hg)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem marked_edge {n : ℕ} (q : PMF ι) (k : ι) (j : Fin n) {τ γ : ℝ}
    (ht : 0 < τ) (hg : 0 < γ) :
    letI := isProbabilityMeasure_expMeasure ht
    let μ := (expMeasure γ).prod (Measure.pi fun _ : Fin n => q.toMeasure.prod (expMeasure τ))
    μ.real {x | (x.2 j).1 = k ∧ (x.2 j).2 < x.1} = (q k).toReal * (τ / (τ + γ)) := by
  let := isProbabilityMeasure_expMeasure hg
  let := isProbabilityMeasure_expMeasure ht
  let ν := fun _ : Fin n => q.toMeasure.prod (expMeasure τ)
  have he : MeasurableSet {x : ℝ × (Fin n → ι × ℝ) | (x.2 j).1 = k ∧ (x.2 j).2 < x.1} :=
    (((measurable_pi_apply j).comp measurable_snd).fst (measurableSet_singleton k)).inter
      (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd).snd measurable_fst)
  have hs : MeasurableSet {t : ℝ × ℝ | t.1 < t.2} := measurableSet_lt measurable_fst measurable_snd
  dsimp only
  rw [← race τ γ ht hg, Measure.real_def, Measure.real_def, ← ENNReal.toReal_mul,
    Measure.prod_apply he, Measure.prod_apply_symm hs,
    ← lintegral_const_mul' _ _ (q.apply_ne_top k)]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro t
  change Measure.pi ν (Function.eval j ⁻¹' ({k} ×ˢ Iio t)) = q k * expMeasure τ (Iio t)
  rw [(measurePreserving_eval ν j).measure_preimage
    ((measurableSet_singleton k).prod measurableSet_Iio).nullMeasurableSet]
  exact (Measure.prod_prod _ _).trans (congrArg (· * expMeasure τ (Iio t))
    (q.toMeasure_apply_singleton k (measurableSet_singleton k)))

/-- With nonnegative transmission rate `τ` and positive recovery rate `γ`, the expected
count of class `k` is its neighbour probability times the number of remaining edges times
`τ / (τ + γ)`. For degrees zero and one the truncated subtraction leaves no edges. -/
theorem expectedOffspring_eq (d : ℕ) (q : PMF ι) (k : ι) {τ γ : ℝ} (ht : 0 ≤ τ) (hg : 0 < γ) :
    expectedOffspring d q τ γ k = (q k).toReal * ((d - 1 : ℕ) : ℝ) * (τ / (τ + γ)) := by
  rcases ht.eq_or_lt with h | ht
  · simp [expectedOffspring, ← h]
  let := isProbabilityMeasure_expMeasure ht
  let := isProbabilityMeasure_expMeasure hg
  let μ := (expMeasure γ).prod (Measure.pi fun _ : Fin (d - 1) => q.toMeasure.prod (expMeasure τ))
  let A (j : Fin (d - 1)) := {x : ℝ × (Fin (d - 1) → ι × ℝ) | (x.2 j).1 = k ∧ (x.2 j).2 < x.1}
  have hm (j) : MeasurableSet (A j) :=
    (((measurable_pi_apply j).comp measurable_snd).fst (measurableSet_singleton k)).inter
      (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd).snd measurable_fst)
  rw [expectedOffspring, dite_eq_left ht]
  trans ∫ x, ∑ j : Fin (d - 1), (A j).indicator (fun _ => (1 : ℝ)) x ∂μ
  · apply integral_congr_ae
    filter_upwards with x
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : (x.2 j).1 = k ∧ (x.2 j).2 < x.1
    · rw [indicator_of_mem (show x ∈ A j from hx), ite_eq_left hx]
    · rw [indicator_of_notMem (show x ∉ A j from hx), ite_eq_right hx]
  rw [integral_finsetSum _ (fun j _ => (integrable_const (1 : ℝ)).indicator (hm j))]
  have avg (j) : (∫ x, (A j).indicator (fun _ => (1 : ℝ)) x ∂μ) =
      (q k).toReal * (τ / (τ + γ)) :=
    (integral_indicator_one (hm j)).trans (marked_edge q k j ht hg)
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- With positive degrees, nonnegative transmission and positive recovery, the normalized
oriented contact counts give each entry of the mean generation matrix. -/
theorem nextGenerationMatrix_entry (degree nodes : ι → ℕ) (contacts : Matrix ι ι ℕ)
    (q : ι → PMF ι) (hd : ∀ k, 1 ≤ degree k)
    (hq : ∀ k m, (q m k).toReal = (contacts k m : ℝ) / (degree m * nodes m : ℕ))
    {τ γ : ℝ} (ht : 0 ≤ τ) (hg : 0 < γ) (k m : ι) :
    nextGenerationMatrix degree q τ γ k m = (contacts k m : ℝ) / (degree m * nodes m : ℕ) *
      ((degree m : ℝ) - 1) * (τ / (τ + γ)) := by
  unfold nextGenerationMatrix
  rw [expectedOffspring_eq _ _ _ ht hg, hq, Nat.cast_sub (hd m), Nat.cast_one]

end WantedExt.Biology.DegreeStructuredNextGenerationMatrixWanted
