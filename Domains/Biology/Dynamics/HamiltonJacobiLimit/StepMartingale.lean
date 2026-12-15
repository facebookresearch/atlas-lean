/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.StepFiltration
public import MathlibExt.Probability.DoobLpInequality

/-!
# Martingale transforms along i.i.d. steps

Draft. For a centered test `φ(y, e)` of the state and the step, an alive set and a state that
are determined by the past, the sums `M n = ∑_{j < n} 1_{alive j} φ(Z j, ω j)` form a martingale
for the step filtration, whose second moment is the sum of the conditional variances, and Doob's
inequality bounds its running maximum.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StepMartingale

open StepFiltration

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  (ν : Measure ((S → S) × ℝ)) [IsProbabilityMeasure ν]

/-- The martingale transform. -/
noncomputable def mart (alive : ℕ → Set (ℕ → (S → S) × ℝ)) (Z : ℕ → (ℕ → (S → S) × ℝ) → S)
    (φ : S → (S → S) × ℝ → ℝ) (n : ℕ) (ω : ℕ → (S → S) × ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (alive j).indicator (fun ω => φ (Z j ω) (ω j)) ω

variable {alive : ℕ → Set (ℕ → (S → S) × ℝ)} {Z : ℕ → (ℕ → (S → S) × ℝ) → S}
  {φ : S → (S → S) × ℝ → ℝ} {w : (S → S) × ℝ → ℝ}

theorem measurable_term (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y)) {j n : ℕ} (hj : j < n) :
    Measurable[past S n] ((alive j).indicator (fun ω => φ (Z j ω) (ω j))) := by
  have hφ2 : Measurable fun p : S × ((S → S) × ℝ) => φ p.1 p.2 :=
    measurable_from_prod_countable_right fun y => hφ y
  have h1 : Measurable[past S n] fun ω : ℕ → (S → S) × ℝ => φ (Z j ω) (ω j) :=
    hφ2.comp (((hZ j).mono (past_mono hj.le) le_rfl).prodMk (measurable_step_past hj))
  exact h1.indicator ((past_mono hj.le) _ (halive j))

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem norm_term_le (hbd : ∀ y e, |φ y e| ≤ w e) (j : ℕ) (ω : ℕ → (S → S) × ℝ) :
    ‖(alive j).indicator (fun ω => φ (Z j ω) (ω j)) ω‖ ≤ |w (ω j)| := by
  rw [Real.norm_eq_abs]
  by_cases h : ω ∈ alive j
  · rw [indicator_of_mem h]; exact (hbd _ _).trans (le_abs_self _)
  · rw [indicator_of_notMem h, abs_zero]; exact abs_nonneg _

omit [Countable S] [MeasurableSingletonClass S] in
theorem memLp_comp_eval {w : (S → S) × ℝ → ℝ} (hw : MemLp w 2 ν) (j : ℕ) :
    MemLp (fun ω : ℕ → (S → S) × ℝ => w (ω j)) 2 (Measure.infinitePi fun _ : ℕ => ν) := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω : ℕ → (S → S) × ℝ => ω j) = ν :=
    Measure.infinitePi_map_eval _ j
  rw [← hmap] at hw
  exact (memLp_map_measure_iff hw.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).1 hw

theorem memLp_term (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y))
    (hw : MemLp w 2 ν) (hbd : ∀ y e, |φ y e| ≤ w e) (j : ℕ) :
    MemLp ((alive j).indicator (fun ω => φ (Z j ω) (ω j))) 2
      (Measure.infinitePi fun _ : ℕ => ν) := by
  refine (memLp_comp_eval ν hw j).norm.of_le ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((measurable_term halive hZ hφ (Nat.lt_succ_self j)).mono (past_le _) le_rfl)
      |>.aestronglyMeasurable
  · rw [norm_norm]
    exact (norm_term_le hbd j ω).trans_eq (Real.norm_eq_abs _).symm

theorem memLp_mart (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y))
    (hw : MemLp w 2 ν) (hbd : ∀ y e, |φ y e| ≤ w e) (n : ℕ) :
    MemLp (mart alive Z φ n) 2 (Measure.infinitePi fun _ : ℕ => ν) := by
  unfold mart
  exact memLp_finsetSum _ fun j _ => memLp_term ν halive hZ hφ hw hbd j

/-- **The martingale transform is a martingale.** -/
theorem martingale_mart (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y))
    (hw : MemLp w 2 ν) (hbd : ∀ y e, |φ y e| ≤ w e) (hmean : ∀ y, ∫ e, φ y e ∂ν = 0) :
    Martingale (mart alive Z φ) (filtration S) (Measure.infinitePi fun _ : ℕ => ν) := by
  have hw1 : Integrable w ν := hw.integrable one_le_two
  refine martingale_of_setIntegral_eq_succ (fun n => ?_)
    (fun n => (memLp_mart ν halive hZ hφ hw hbd n).integrable one_le_two) (fun n s hs => ?_)
  · unfold mart
    refine (Finset.measurable_sum _ fun j hj => ?_).stronglyMeasurable
    exact measurable_term halive hZ hφ (Finset.mem_range.mp hj)
  · have hsum : mart alive Z φ (n + 1) = fun ω => mart alive Z φ n ω +
        (alive n).indicator (fun ω => φ (Z n ω) (ω n)) ω := by
      funext ω; simp [mart, Finset.sum_range_succ]
    rw [hsum, integral_add (((memLp_mart ν halive hZ hφ hw hbd n).integrable
      one_le_two).integrableOn) ((memLp_term ν halive hZ hφ hw hbd n).integrable
      one_le_two).integrableOn]
    have hzero : ∫ ω in s, (alive n).indicator (fun ω => φ (Z n ω) (ω n)) ω
        ∂(Measure.infinitePi fun _ : ℕ => ν) = 0 := by
      rw [setIntegral_indicator ((past_le n) _ (halive n)),
        setIntegral_step_state ν n (hs.inter (halive n)) (hZ n) hφ hw1 hbd]
      simp [hmean]
    rw [hzero, add_zero]

/-- **Second moment of the martingale transform**: the sum of the conditional variances. -/
theorem integral_sq_mart (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y))
    (hw : MemLp w 2 ν) (hbd : ∀ y e, |φ y e| ≤ w e) (hmean : ∀ y, ∫ e, φ y e ∂ν = 0) (n : ℕ) :
    ∫ ω, (mart alive Z φ n ω) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∑ j ∈ Finset.range n, ∫ ω in alive j, (∫ e, (φ (Z j ω) e) ^ 2 ∂ν)
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  set μ := Measure.infinitePi fun _ : ℕ => ν
  have hmart := martingale_mart ν halive hZ hφ hw hbd hmean
  have hL2 := memLp_mart ν halive hZ hφ hw hbd
  have hQ := hmart.integral_predictableQuadraticVariation hL2 n
  have h0 : ∫ ω, (mart alive Z φ 0 ω) ^ 2 ∂μ = 0 := by simp [mart]
  rw [h0, sub_zero] at hQ
  rw [← hQ]
  simp only [predictableQuadraticVariation]
  rw [integral_finsetSum _ (fun k _ => integrable_condExp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_condExp ((filtration S).le k)]
  have hdiff : (fun ω => (mart alive Z φ (k + 1) ω - mart alive Z φ k ω) ^ 2) =
      (alive k).indicator (fun ω => (φ (Z k ω) (ω k)) ^ 2) := by
    funext ω
    simp only [mart, Finset.sum_range_succ, add_sub_cancel_left]
    by_cases h : ω ∈ alive k
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [hdiff, integral_indicator ((past_le k) _ (halive k))]
  have hw2 : Integrable (fun e => (w e) ^ 2) ν := hw.integrable_sq
  have := setIntegral_step_state ν k (halive k) (hZ k) (φ := fun y e => (φ y e) ^ 2)
    (fun y => (hφ y).pow_const 2) hw2 (fun y e => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h := hbd y e
      nlinarith [abs_nonneg (φ y e), sq_abs (φ y e)])
  simpa using this

/-- **Doob's inequality for the martingale transform.** -/
theorem integral_sup_sq_mart_le (halive : ∀ j, MeasurableSet[past S j] (alive j))
    (hZ : ∀ j, Measurable[past S j] (Z j)) (hφ : ∀ y, Measurable (φ y))
    (hw : MemLp w 2 ν) (hbd : ∀ y e, |φ y e| ≤ w e) (hmean : ∀ y, ∫ e, φ y e ∂ν = 0) (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k => |mart alive Z φ k ω|) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => ν) ≤
      4 * ∑ j ∈ Finset.range n, ∫ ω in alive j, (∫ e, (φ (Z j ω) e) ^ 2 ∂ν)
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  rw [← integral_sq_mart ν halive hZ hφ hw hbd hmean n]
  exact (martingale_mart ν halive hZ hφ hw hbd hmean).doob_sq_maximal_ineq
    (memLp_mart ν halive hZ hφ hw hbd) n

end StepMartingale

end WantedExt.Biology.HamiltonJacobiLimitWanted
