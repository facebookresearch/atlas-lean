/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.StepMartingale
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.TimeBound
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# The compensated increments of an observable of the jump–hold chain

Draft. For an observable `f` whose jumps from the states of a set `U` are at most `κ`, the
increment test `φ(y, e) = 1_U(y) (clamp(f(e.1 y) - f y) - e.2 D(y))`, with `D(y)` the mean
clamped jump, is centered under the step law, dominated by `κ (1 + |e.2|)`, and almost surely
equal along the chain to `f(Y (j+1)) - f(Y j) - E j D(Y j)`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal

namespace Compensated

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- Clamping to `[-κ, κ]`. -/
def clamp (κ a : ℝ) : ℝ := max (-κ) (min a κ)

theorem abs_clamp_le {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) : |clamp κ a| ≤ κ := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem clamp_of_abs_le {κ a : ℝ} (h : |a| ≤ κ) : clamp κ a = a := by
  unfold clamp
  rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

variable (P : S → PMF S) (f : S → ℝ) (κ : ℝ) (U : Set S)

/-- The mean clamped jump of `f` from `y`. -/
noncomputable def drift (y : S) : ℝ :=
  ∫ e, clamp κ (f (e.1 y) - f y) ∂JumpHold.stepMeasure P

/-- The compensated increment test. -/
noncomputable def test (y : S) (e : (S → S) × ℝ) : ℝ :=
  U.indicator (fun y => clamp κ (f (e.1 y) - f y) - e.2 * drift P f κ y) y

variable {P f κ U}

omit [Countable S] [MeasurableSingletonClass S] in
theorem abs_drift_le (hκ : 0 ≤ κ) (y : S) : |drift P f κ y| ≤ κ := by
  unfold drift
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ e, |clamp κ (f (e.1 y) - f y)| ∂JumpHold.stepMeasure P ≤ ∫ _e, κ ∂JumpHold.stepMeasure P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun e => abs_clamp_le hκ _)
    _ = κ := by simp

theorem measurable_clampJump (y : S) :
    Measurable fun e : (S → S) × ℝ => clamp κ (f (e.1 y) - f y) := by
  unfold clamp
  have : Measurable fun e : (S → S) × ℝ => f (e.1 y) :=
    (measurable_of_countable f).comp ((measurable_pi_apply y).comp measurable_fst)
  fun_prop

theorem measurable_test (y : S) : Measurable (test P f κ U y) := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    exact (measurable_clampJump y).sub (measurable_snd.mul_const _)
  · simp only [indicator_of_notMem hy]
    exact measurable_const

omit [Countable S] [MeasurableSingletonClass S] in
theorem abs_test_le (hκ : 0 ≤ κ) (y : S) (e : (S → S) × ℝ) :
    |test P f κ U y e| ≤ κ + κ * |e.2| := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    refine (abs_sub _ _).trans (add_le_add (abs_clamp_le hκ _) ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_drift_le hκ y) (abs_nonneg _)
  · simp only [indicator_of_notMem hy, abs_zero]
    positivity

omit [Countable S] [MeasurableSingletonClass S] in
theorem map_snd_stepMeasure :
    (JumpHold.stepMeasure P).map Prod.snd = expMeasure 1 := JumpHold.stepMeasure_map_snd P

omit [Countable S] [MeasurableSingletonClass S] in
theorem integrable_snd_stepMeasure :
    Integrable (fun e : (S → S) × ℝ => e.2) (JumpHold.stepMeasure P) := by
  have h := integrable_id_expMeasure (r := 1) one_pos
  rw [← map_snd_stepMeasure (P := P)] at h
  exact (integrable_map_measure h.1 measurable_snd.aemeasurable).1 h

omit [Countable S] [MeasurableSingletonClass S] in
theorem integral_snd_stepMeasure :
    ∫ e : (S → S) × ℝ, e.2 ∂JumpHold.stepMeasure P = 1 := by
  have h := integral_map (φ := Prod.snd) (f := fun x : ℝ => x) (μ := JumpHold.stepMeasure P)
    measurable_snd.aemeasurable aestronglyMeasurable_id
  rw [map_snd_stepMeasure] at h
  rw [← h]
  simpa using integral_id_expMeasure (r := 1) one_pos

omit [Countable S] [MeasurableSingletonClass S] in
theorem memLp_snd_stepMeasure :
    MemLp (fun e : (S → S) × ℝ => e.2) 2 (JumpHold.stepMeasure P) := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) := integrable_pow_expMeasure one_pos 2
  have h2 : MemLp (id : ℝ → ℝ) 2 (expMeasure 1) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using hi
  rw [← map_snd_stepMeasure (P := P)] at h2
  exact (memLp_map_measure_iff h2.aestronglyMeasurable measurable_snd.aemeasurable).1 h2

omit [Countable S] [MeasurableSingletonClass S] in
theorem memLp_weight :
    MemLp (fun e : (S → S) × ℝ => κ + κ * |e.2|) 2 (JumpHold.stepMeasure P) :=
  (memLp_const κ).add ((memLp_snd_stepMeasure (P := P)).norm.const_mul κ |>.congr_norm
    (by fun_prop) (Eventually.of_forall fun e => by simp [Real.norm_eq_abs]))

theorem integral_test (hκ : 0 ≤ κ) (y : S) :
    ∫ e, test P f κ U y e ∂JumpHold.stepMeasure P = 0 := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    have hc : Integrable (fun e : (S → S) × ℝ => clamp κ (f (e.1 y) - f y))
        (JumpHold.stepMeasure P) := by
      refine (integrable_const κ).mono' (measurable_clampJump y).aestronglyMeasurable
        (Eventually.of_forall fun e => ?_)
      rw [Real.norm_eq_abs]
      exact abs_clamp_le hκ _
    rw [integral_sub hc ((integrable_snd_stepMeasure (P := P)).mul_const _), integral_mul_const,
      integral_snd_stepMeasure, one_mul]
    simp [drift]
  · simp [indicator_of_notMem hy]

/-- The second moment of the test is controlled by the second moment of the clamped jump and the
drift. -/
theorem integral_test_sq_le (hκ : 0 ≤ κ) (y : S) :
    ∫ e, (test P f κ U y e) ^ 2 ∂JumpHold.stepMeasure P ≤
      2 * ∫ e, (clamp κ (f (e.1 y) - f y)) ^ 2 ∂JumpHold.stepMeasure P +
        4 * (drift P f κ y) ^ 2 := by
  have hsq : ∫ e : (S → S) × ℝ, e.2 ^ 2 ∂JumpHold.stepMeasure P = 2 := by
    have h := integral_map (φ := Prod.snd) (f := fun x : ℝ => x ^ 2)
      (μ := JumpHold.stepMeasure P) measurable_snd.aemeasurable (by fun_prop)
    rw [map_snd_stepMeasure] at h
    rw [← h]
    simpa using integral_sq_expMeasure (r := 1) one_pos
  have hc2 : Integrable (fun e : (S → S) × ℝ => (clamp κ (f (e.1 y) - f y)) ^ 2)
      (JumpHold.stepMeasure P) :=
    (integrable_const (κ ^ 2)).mono' ((measurable_clampJump y).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le hκ _) 2)
  have he2 : Integrable (fun e : (S → S) × ℝ => e.2 ^ 2) (JumpHold.stepMeasure P) :=
    (memLp_snd_stepMeasure (P := P)).integrable_sq
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    calc ∫ e, (clamp κ (f (e.1 y) - f y) - e.2 * drift P f κ y) ^ 2 ∂JumpHold.stepMeasure P
        ≤ ∫ e, (2 * (clamp κ (f (e.1 y) - f y)) ^ 2 + 2 * (drift P f κ y) ^ 2 * e.2 ^ 2)
            ∂JumpHold.stepMeasure P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            ((hc2.const_mul 2).add (he2.const_mul _)) (Eventually.of_forall fun e => ?_)
          nlinarith [sq_nonneg (clamp κ (f (e.1 y) - f y) + e.2 * drift P f κ y)]
      _ = 2 * ∫ e, (clamp κ (f (e.1 y) - f y)) ^ 2 ∂JumpHold.stepMeasure P +
            4 * (drift P f κ y) ^ 2 := by
          rw [integral_add (hc2.const_mul 2) (he2.const_mul _), integral_const_mul,
            integral_const_mul, hsq]
          ring
  · simp only [indicator_of_notMem hy]
    have h1 : 0 ≤ ∫ e, (clamp κ (f (e.1 y) - f y)) ^ 2 ∂JumpHold.stepMeasure P :=
      integral_nonneg fun _ => sq_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

/-- The states have been in `U` up to step `j`. -/
def inU (x : S) (U : Set S) (j : ℕ) : Set (ℕ → (S → S) × ℝ) :=
  {ω | ∀ i ≤ j, ctmcJumpChain x ω i ∈ U}

theorem measurableSet_inU (x : S) (U : Set S) (j : ℕ) :
    MeasurableSet[StepFiltration.past S j] (inU x U j) := by
  have : inU x U j = ⋂ i ∈ Finset.range (j + 1), {ω | ctmcJumpChain x ω i ∈ U} := by
    ext ω; simp [inU]
  rw [this]
  refine MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet fun i hi => ?_
  exact StepFiltration.measurable_jumpChain_past x
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ((Set.to_countable U).measurableSet)

/-- The alive events: in `U` up to step `j`, and the `j`-th jump before `t`. -/
def alive (q : S → ℝ) (x : S) (U : Set S) (t : ℝ) (j : ℕ) : Set (ℕ → (S → S) × ℝ) :=
  inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t}

theorem measurableSet_alive (q : S → ℝ) (x : S) (U : Set S) (t : ℝ) (j : ℕ) :
    MeasurableSet[StepFiltration.past S j] (alive q x U t j) :=
  (measurableSet_inU x U j).inter
    (measurableSet_le (TimeBound.measurable_jumpTime_past q x j) measurable_const)

/-- **Doob bound for the compensated increments.** -/
theorem integral_sup_sq_le (hκ : 0 ≤ κ) (x : S) (q : S → ℝ) (hq0 : ∀ y, 0 < q y)
    (hq1 : ∀ y ∈ U, 1 ≤ q y) {G₀ : ℝ} (hG₀ : 0 ≤ G₀)
    (hG : ∀ y ∈ U, q y * ∫ e, (test P f κ U y e) ^ 2 ∂JumpHold.stepMeasure P ≤ G₀)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) *
      ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k =>
        |StepMartingale.mart (alive q x U t) (fun j ω => ctmcJumpChain x ω j)
          (test P f κ U) k ω|) ^ 2 ∂JumpHold.inputMeasure P ≤ 4 * (G₀ * (t + 1)) := by
  set ν := JumpHold.stepMeasure P
  have hc₀ : 0 ≤ ∫ e, min (max e.2 0) 1 ∂ν :=
    integral_nonneg fun e => le_min (le_max_right _ _) zero_le_one
  have hDoob := StepMartingale.integral_sup_sq_mart_le ν (alive := alive q x U t)
    (Z := fun j ω => ctmcJumpChain x ω j) (φ := test P f κ U)
    (w := fun e => κ + κ * |e.2|) (fun j => measurableSet_alive q x U t j)
    (fun j => StepFiltration.measurable_jumpChain_past x le_rfl) measurable_test
    (memLp_weight (P := P)) (fun y e => abs_test_le hκ y e) (fun y => integral_test hκ y) n
  set g : S → ℝ := U.indicator fun y => q y * ∫ e, (test P f κ U y e) ^ 2 ∂ν
  have hg0 : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun y _ => mul_nonneg (hq0 y).le
    (integral_nonneg fun _ => sq_nonneg _)) y
  have hgG : ∀ y, g y ≤ G₀ := fun y => by
    by_cases hy : y ∈ U
    · rw [show g y = _ from indicator_of_mem hy _]; exact hG y hy
    · rw [show g y = 0 from indicator_of_notMem hy _]; exact hG₀
  have hgq : ∀ y, 0 < g y → 1 ≤ q y := fun y hy => by
    by_contra h
    have hyU : y ∉ U := fun hU => h (hq1 y hU)
    rw [show g y = 0 from indicator_of_notMem hyU _] at hy
    exact lt_irrefl 0 hy
  have hclock : ∀ᵐ e ∂ν, 0 ≤ e.2 := by
    have h := JumpHold.ae_clock_nonneg P
    have hmap : (JumpHold.inputMeasure P).map (fun ω => ω 0) = ν := by
      unfold JumpHold.inputMeasure; exact Measure.infinitePi_map_eval _ 0
    have hs : MeasurableSet {e : (S → S) × ℝ | 0 ≤ e.2} :=
      measurableSet_le measurable_const measurable_snd
    rw [← hmap]
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable hs).2 (h.mono fun ω hω => hω 0)
  have hocc := TimeBound.occupation_le ν hclock q hq0 x (alive := inU x U)
    (fun j => measurableSet_inU x U j) g hg0 hgq hgG ht n
  have heq : ∀ j, ∫ ω in alive q x U t j, (∫ e, (test P f κ U (ctmcJumpChain x ω j) e) ^ 2 ∂ν)
      ∂Measure.infinitePi (fun _ : ℕ => ν) =
      ∫ ω in inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
        g (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
          ∂Measure.infinitePi (fun _ : ℕ => ν) := by
    intro j
    refine setIntegral_congr_fun ((StepFiltration.past_le j) _ (measurableSet_alive q x U t j))
      fun ω hω => ?_
    have hU : ctmcJumpChain x ω j ∈ U := hω.1 j le_rfl
    simp only [g, indicator_of_mem hU]
    field_simp [(hq0 _).ne']
  rw [Finset.sum_congr rfl fun j _ => heq j] at hDoob
  unfold JumpHold.inputMeasure
  calc (∫ e, min (max e.2 0) 1 ∂ν) * ∫ ω, ((Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one fun k => |StepMartingale.mart (alive q x U t)
          (fun j ω => ctmcJumpChain x ω j) (test P f κ U) k ω|) ^ 2
          ∂Measure.infinitePi (fun _ : ℕ => ν)
      ≤ (∫ e, min (max e.2 0) 1 ∂ν) * (4 * ∑ j ∈ Finset.range n,
          ∫ ω in inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
            g (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
            ∂Measure.infinitePi (fun _ : ℕ => ν)) := mul_le_mul_of_nonneg_left hDoob hc₀
    _ = 4 * ((∫ e, min (max e.2 0) 1 ∂ν) * ∑ j ∈ Finset.range n,
          ∫ ω in inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
            g (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
            ∂Measure.infinitePi (fun _ : ℕ => ν)) := by ring
    _ ≤ 4 * (G₀ * (t + 1)) := by linarith [hocc]

omit [Countable S] [MeasurableSingletonClass S] in
/-- The truncated clock mean `c₀ = ∫ min(E⁺, 1)` is positive. -/
theorem clockMean_pos : 0 < ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hmap := map_snd_stepMeasure (P := P)
  have h1 : ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P =
      ∫ x, min (max x 0) 1 ∂expMeasure 1 := by
    rw [← hmap, integral_map measurable_snd.aemeasurable (by fun_prop)]
  rw [h1]
  have hnn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ => min (max x 0) 1 :=
    Eventually.of_forall fun x => le_min (le_max_right _ _) zero_le_one
  have hint : Integrable (fun x : ℝ => min (max x 0) 1) (expMeasure 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
      exact min_le_right _ _)
  refine lt_of_le_of_ne (integral_nonneg fun x => le_min (le_max_right _ _) zero_le_one)
    fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
  have hle : ∀ᵐ x ∂expMeasure 1, x ≤ 0 := hae.mono fun x hx => by
    simp only [Pi.zero_apply] at hx
    by_contra h
    push Not at h
    have : 0 < min (max x 0) 1 := lt_min (lt_max_of_lt_left h) one_pos
    linarith
  have hmean := integral_id_expMeasure (r := 1) one_pos
  have : ∫ x, x ∂expMeasure 1 ≤ 0 := integral_nonpos_of_ae hle
  rw [inv_one] at hmean
  linarith

/-- **Maximal inequality in probability for the compensated increments.** -/
theorem measure_exists_ge (hκ : 0 ≤ κ) (x : S) (q : S → ℝ) (hq0 : ∀ y, 0 < q y)
    (hq1 : ∀ y ∈ U, 1 ≤ q y) {G₀ : ℝ} (hG₀ : 0 ≤ G₀)
    (hG : ∀ y ∈ U, q y * ∫ e, (test P f κ U y e) ^ 2 ∂JumpHold.stepMeasure P ≤ G₀)
    {t : ℝ} (ht : 0 ≤ t) {η : ℝ} (hη : 0 < η) :
    JumpHold.inputMeasure P {ω | ∃ k, η ≤ |StepMartingale.mart (alive q x U t)
        (fun j ω => ctmcJumpChain x ω j) (test P f κ U) k ω|} ≤
      ENNReal.ofReal (4 * (G₀ * (t + 1)) /
        ((∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) * η ^ 2)) := by
  set μ := JumpHold.inputMeasure P
  set M := StepMartingale.mart (alive q x U t) (fun j ω => ctmcJumpChain x ω j) (test P f κ U)
  set c₀ := ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P
  have hc₀ : 0 < c₀ := clockMean_pos
  set X : ℕ → (ℕ → (S → S) × ℝ) → ℝ := fun n ω =>
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => |M k ω|
  have hL2 : ∀ k, MemLp (M k) 2 μ := fun k => StepMartingale.memLp_mart
    (JumpHold.stepMeasure P) (fun j => measurableSet_alive q x U t j)
    (fun j => StepFiltration.measurable_jumpChain_past x le_rfl) measurable_test
    (memLp_weight (P := P)) (fun y e => abs_test_le hκ y e) k
  have hbound : ∀ n, μ {ω | η ≤ X n ω} ≤
      ENNReal.ofReal (4 * (G₀ * (t + 1)) / (c₀ * η ^ 2)) := by
    intro n
    have hX2 : ∀ ω, (X n ω) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), (M k ω) ^ 2 := by
      intro ω
      obtain ⟨k, hk, hkX⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun k => |M k ω|)
      change (Finset.range (n + 1)).sup' _ (fun k => |M k ω|) ^ 2 ≤ _
      rw [hkX, sq_abs]
      exact Finset.single_le_sum (f := fun k => (M k ω) ^ 2) (fun i _ => sq_nonneg _) hk
    have hMm : ∀ k, Measurable (M k) := fun k => by
      refine Finset.measurable_sum _ fun j hj => ?_
      exact (StepMartingale.measurable_term (fun j => measurableSet_alive q x U t j)
        (fun j => StepFiltration.measurable_jumpChain_past x le_rfl) measurable_test
        (Nat.lt_succ_self j)).mono (StepFiltration.past_le _) le_rfl
    have hint : Integrable (fun ω => (X n ω) ^ 2) μ := by
      refine (integrable_finsetSum (Finset.range (n + 1))
        fun k _ => (hL2 k).integrable_sq).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · have : Measurable fun ω => X n ω :=
          Finset.measurable_range_sup'' (f := fun k ω => |M k ω|) fun k _ =>
            continuous_abs.measurable.comp (hMm k)
        exact (this.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hX2 ω
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X n ω))
      hint (η ^ 2)
    have hDoob := integral_sup_sq_le hκ x q hq0 hq1 hG₀ hG ht n
    have hsub : {ω | η ≤ X n ω} ⊆ {ω | η ^ 2 ≤ (X n ω) ^ 2} := fun ω hω =>
      pow_le_pow_left₀ hη.le hω 2
    calc μ {ω | η ≤ X n ω} ≤ μ {ω | η ^ 2 ≤ (X n ω) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (μ.real {ω | η ^ 2 ≤ (X n ω) ^ 2}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (4 * (G₀ * (t + 1)) / (c₀ * η ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity)]
        nlinarith
  have hU : {ω | ∃ k, η ≤ |M k ω|} = ⋃ n, {ω | η ≤ X n ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.trans (Finset.le_sup' (fun k => |M k ω|) (Finset.self_mem_range_succ k))⟩
    · rintro ⟨n, hn⟩
      obtain ⟨k, -, hkX⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun k => |M k ω|)
      exact ⟨k, hkX ▸ hn⟩
  rw [hU]
  have hmono : Monotone fun n => {ω | η ≤ X n ω} := by
    intro a b hab ω hω
    change η ≤ X a ω at hω
    change η ≤ X b ω
    exact hω.trans (Finset.sup'_mono _ (Finset.range_subset_range.2 (by omega)) _)
  rw [hmono.measure_iUnion]
  exact iSup_le hbound

omit [Countable S] [MeasurableSingletonClass S] in
/-- Along the chain, while the states stay in `U`, the martingale transform is the observable's
increment minus the clock-weighted drifts. -/
theorem mart_eq (hκU : ∀ y ∈ U, ∀ z ∈ (P y).support, |f z - f y| ≤ κ) (q : S → ℝ)
    (hq0 : ∀ y, 0 < q y) (x : S) (t : ℝ) {ω : ℕ → (S → S) × ℝ}
    (hsupp : ∀ j y, (ω j).1 y ∈ (P y).support) (hE : ∀ j, 0 ≤ (ω j).2) {k : ℕ}
    (hk : ω ∈ alive q x U t k) :
    StepMartingale.mart (alive q x U t) (fun j ω => ctmcJumpChain x ω j) (test P f κ U) k ω =
      f (ctmcJumpChain x ω k) - f x -
        ∑ j ∈ Finset.range k, (ω j).2 * drift P f κ (ctmcJumpChain x ω j) := by
  have hmono : Monotone (JumpHold.jumpTime q x ω) := monotone_nat_of_le_succ fun j => by
    simp only [JumpHold.jumpTime, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (hE j) (hq0 _).le)
  have halive : ∀ j ≤ k, ω ∈ alive q x U t j := fun j hj =>
    ⟨fun i hi => hk.1 i (hi.trans hj), (hmono hj).trans hk.2⟩
  induction k with
  | zero => simp [StepMartingale.mart, ctmcJumpChain]
  | succ k ih =>
    have hk' : ω ∈ alive q x U t k := halive k (Nat.le_succ k)
    rw [StepMartingale.mart, Finset.sum_range_succ, ← StepMartingale.mart,
      ih hk' (fun j hj => halive j (hj.trans (Nat.le_succ k))), indicator_of_mem hk']
    have hU : ctmcJumpChain x ω k ∈ U := hk'.1 k le_rfl
    simp only [test, indicator_of_mem hU]
    have hstep : ctmcJumpChain x ω (k + 1) = (ω k).1 (ctmcJumpChain x ω k) := rfl
    rw [clamp_of_abs_le (hκU _ hU _ (hsupp k _)), Finset.sum_range_succ, hstep]
    ring

omit [Countable S] [MeasurableSingletonClass S] in
/-- At a jump index whose predecessors were alive, the martingale transform is the observable's
increment minus the clock-weighted drifts. -/
theorem mart_eq_of_lt (hκU : ∀ y ∈ U, ∀ z ∈ (P y).support, |f z - f y| ≤ κ) (q : S → ℝ)
    (x : S) (t : ℝ) {ω : ℕ → (S → S) × ℝ} (hsupp : ∀ j y, (ω j).1 y ∈ (P y).support) {k : ℕ}
    (hk : ∀ j < k, ω ∈ alive q x U t j) :
    StepMartingale.mart (alive q x U t) (fun j ω => ctmcJumpChain x ω j) (test P f κ U) k ω =
      f (ctmcJumpChain x ω k) - f x -
        ∑ j ∈ Finset.range k, (ω j).2 * drift P f κ (ctmcJumpChain x ω j) := by
  induction k with
  | zero => simp [StepMartingale.mart, ctmcJumpChain]
  | succ k ih =>
    have hk' : ω ∈ alive q x U t k := hk k (Nat.lt_succ_self k)
    rw [StepMartingale.mart, Finset.sum_range_succ, ← StepMartingale.mart,
      ih (fun j hj => hk j (hj.trans (Nat.lt_succ_self k))), indicator_of_mem hk']
    have hU : ctmcJumpChain x ω k ∈ U := hk'.1 k le_rfl
    simp only [test, indicator_of_mem hU]
    have hstep : ctmcJumpChain x ω (k + 1) = (ω k).1 (ctmcJumpChain x ω k) := rfl
    rw [clamp_of_abs_le (hκU _ hU _ (hsupp k _)), Finset.sum_range_succ, hstep]
    ring

end Compensated

end WantedExt.Biology.HamiltonJacobiLimitWanted
