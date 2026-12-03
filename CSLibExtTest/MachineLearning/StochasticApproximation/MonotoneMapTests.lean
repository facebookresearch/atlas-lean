/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.MonotoneMap
public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Tests for convergence of asynchronous stochastic approximation for a monotone map

* `tM1_tendsto`: the halving map toward `1` meets Assumption 4, Theorem 1 bounds its iterates,
  and Theorem 2 gives convergence to `1 ≠ 0`;
* `tM2_avg_upper`, `tM2_avg_lower`: the averaging sequences of Lemmas 4 and 5 on the halving map;
* `monotoneMap_needs_monotone`, `monotoneMap_needs_unique`, `monotoneMap_needs_delay_limit`:
  monotonicity, uniqueness of the fixed point and Assumption 1 are necessary;
* `tB1_not_ae_tendsto`: the boundary example meets every hypothesis of Theorem 2 except the
  square-summability of the steps, and its iterates do not converge almost surely;
* `tC6_qlearning_monotone`: Theorem 2 instantiated at the Q-form operator with no adapter.
-/

@[expose] public section

namespace Cslib.MachineLearning.MonotoneMapTests

open MeasureTheory Filter Topology
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Boundedness
open Cslib.MachineLearning.StochasticApproximation.Contraction
open Cslib.MachineLearning.StochasticApproximation.MonotoneMap

/-! ### Shared models (copied from the contraction tests) -/

def unitWeight : Unit → ℝ := fun _ => 1

/-- The constant filtration of the one-point space. -/
def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤

/-- Harmonic step sizes `α t = 1 / (t + 1)`. -/
noncomputable def harmonicStep {ι Ω : Type*} : ι → ℕ → Ω → ℝ := fun _ t _ => 1 / ((t : ℝ) + 1)

theorem harmonicStep_mem {ι Ω : Type*} (i : ι) (t : ℕ) (ω : Ω) :
    harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [harmonicStep, Set.mem_Icc]
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have hn := Nat.cast_nonneg (α := ℝ) t
    linarith
  exact ⟨le_of_lt (one_div_pos.mpr hpos), (div_le_one hpos).mpr hle⟩

theorem harmonicStep_tendsto {ι Ω : Type*} (i : ι) (ω : Ω) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω) atTop atTop := by
  simpa [harmonicStep] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem sa_t_sq_aux (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤
      2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have hterm : (1 / ((n : ℝ) + 1)) ^ 2 ≤
        2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
      have h1n : (n : ℝ) + 1 ≠ 0 := ne_of_gt h1
      have h2n : (n : ℝ) + 2 ≠ 0 := ne_of_gt h2
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

theorem harmonicStep_sq_le {ι Ω : Type*} (i : ι) (ω : Ω) (n : ℕ) :
    ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ 2 := by
  simp only [harmonicStep]
  calc ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2
      ≤ 2 - 2 / ((n : ℝ) + 1) := sa_t_sq_aux n
    _ ≤ 2 := by
      have hnn : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      linarith

/-- Every function on the one-point space is strongly measurable, for every σ-algebra. -/
theorem stronglyMeasurable_unit {m : MeasurableSpace Unit} {β : Type*} [TopologicalSpace β]
    (f : Unit → β) : StronglyMeasurable[m] f := by
  have hf : f = fun _ => f () := by
    funext u
    cases u
    rfl
  rw [hf]
  exact stronglyMeasurable_const

private theorem sa_t_centered_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure[m0] Ω} {m : MeasurableSpace Ω} {B : Ω → ℝ}
    (hB : ∀ ω, B ω = 0) : IsCenteredNoise m μ (fun _ => 0) B := by
  refine ⟨?_, ?_⟩
  · have h0 : (fun _ : Ω => ENNReal.ofReal ((0 : ℝ) ^ 2)) = 0 := by
      funext ω
      simp
    have hB0 : (fun ω : Ω => ENNReal.ofReal (B ω)) = 0 := by
      funext ω
      simp [hB ω]
    rw [h0, hB0, condLExp_zero]
  · have hpos : (fun _ : Ω => ENNReal.ofReal (0 : ℝ)) = 0 := by
      funext ω
      simp
    have hneg : (fun _ : Ω => ENNReal.ofReal (-(0 : ℝ))) = 0 := by
      funext ω
      simp
    rw [hpos, hneg, condLExp_zero]

/-- The halving map toward `1`. -/
noncomputable def halveMap : (Unit → ℝ) → Unit → ℝ := fun y i => (y i + 1) / 2

/-- Its asynchronous iterate from `0` with harmonic steps, zero noise and no delays. -/
noncomputable def halveIterate : ℕ → Unit → Unit → ℝ
  | 0, _, _ => 0
  | t + 1, ω, i =>
      halveIterate t ω i +
        harmonicStep i t ω * ((halveIterate t ω i + 1) / 2 - halveIterate t ω i)

/-- The stuck iterate of `F y = y / 2` from `x 0 = 1` when every read is the initial state. -/
noncomputable def stuckIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => if t = 0 then 1 else 1 / 2

/-! ### Positive controls -/

private theorem mm_tc_halve_iterate (t : ℕ) (ω : Unit) (i : Unit) :
    halveIterate (t + 1) ω i = halveIterate t ω i +
      harmonicStep i t ω * ((halveIterate t ω i + 1) / 2 - halveIterate t ω i) := rfl

private theorem mm_tc_halve_async : IsAsyncIteration halveMap harmonicStep
    (fun _ _ _ => 0) (fun _ _ t _ => t) halveIterate := by
  intro t ω i
  have hdelay : delayedState halveIterate (fun _ _ t _ => t) i t ω = halveIterate t ω := rfl
  have hmap : halveMap (halveIterate t ω) i = (halveIterate t ω i + 1) / 2 := rfl
  rw [mm_tc_halve_iterate t ω i, hdelay, hmap]
  ring

private theorem mm_tc_centered_zero {ι : Type*} (x : ℕ → Unit → ι → ℝ) (i : ι) (t : ℕ) :
    IsCenteredNoise (unitFiltration t) (Measure.dirac ()) ((fun _ _ _ => (0 : ℝ)) i t)
      fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 :=
  sa_t_centered_zero (fun ω => by simp)

private theorem mm_tc_halve_growth (y : Unit → ℝ) :
    weightedMaxNorm unitWeight (halveMap y) ≤
      1 / 2 * weightedMaxNorm unitWeight y + 1 / 2 := by
  have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => one_pos
  have hW0 : 0 ≤ weightedMaxNorm unitWeight y := weightedMaxNorm_nonneg hv y
  have hpt : ∀ i : Unit, |y i| ≤ unitWeight i * weightedMaxNorm unitWeight y :=
    fun i => abs_le_mul_weightedMaxNorm hv y i
  refine weightedMaxNorm_le hv ?_ (fun i => ?_)
  · linarith
  · have h1 := hpt i
    have hu : unitWeight i = 1 := rfl
    rw [hu] at h1 ⊢
    have habs : |y i + 1| ≤ |y i| + 1 := by
      simpa using abs_add_le (y i) (1 : ℝ)
    have hdiv : |(y i + 1) / 2| ≤ (|y i| + 1) / 2 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hmap : halveMap y i = (y i + 1) / 2 := rfl
    rw [hmap]
    linarith

/-- **Positive control and Theorem 1 then Theorem 2.** The halving map toward `1` is monotone and
continuous, `1` is its only fixed point, and it satisfies Assumption 4(d); its iterate with
harmonic steps, zero noise and no delays is bounded (Theorem 1, `ae_bounded_of_growth`, in the
form of Theorem 2's boundedness hypothesis) and converges to `1` (Theorem 2). -/
theorem tM1_tendsto :
    Monotone halveMap ∧ Continuous halveMap ∧ halveMap (fun _ => 1) = (fun _ => 1) ∧
      (∀ y, halveMap y = y → y = fun _ => 1) ∧
      (∀ y r, 0 < r → (fun i => halveMap y i - r) ≤ halveMap (fun i => y i - r) ∧
        halveMap (fun i => y i - r) ≤ halveMap (fun i => y i + r) ∧
        halveMap (fun i => y i + r) ≤ fun i => halveMap y i + r) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t i, |halveIterate t ω i| ≤ K) ∧
      ∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => halveIterate t ω) atTop (𝓝 (fun _ => 1)) := by
  have hmono : Monotone halveMap := by
    intro a b hab i
    change (a i + 1) / 2 ≤ (b i + 1) / 2
    have h := hab i
    linarith
  have hcont : Continuous halveMap := by
    rw [show halveMap = fun y : Unit → ℝ => fun i => (y i + 1) / 2 from rfl]
    refine continuous_pi_iff.mpr (fun i => ?_)
    change Continuous fun y : Unit → ℝ => (y i + 1) / 2
    continuity
  have hfix : halveMap (fun _ => 1) = (fun _ => 1) := by
    funext i
    change ((1 : ℝ) + 1) / 2 = 1
    norm_num
  have huniq : ∀ y, halveMap y = y → y = fun _ => 1 := by
    intro y hy
    funext i
    have h : (y i + 1) / 2 = y i := congrFun hy i
    change y i = 1
    linarith
  have h4d : ∀ y r, 0 < r → (fun i => halveMap y i - r) ≤ halveMap (fun i => y i - r) ∧
      halveMap (fun i => y i - r) ≤ halveMap (fun i => y i + r) ∧
      halveMap (fun i => y i + r) ≤ fun i => halveMap y i + r := by
    intro y r hr
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change (y i + 1) / 2 - r ≤ (y i - r + 1) / 2
      linarith
    · intro i
      change (y i - r + 1) / 2 ≤ (y i + r + 1) / 2
      linarith
    · intro i
      change (y i + r + 1) / 2 ≤ (y i + 1) / 2 + r
      linarith
  have hF_meas : Measurable halveMap := hcont.measurable
  have hbdd : ∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t i, |halveIterate t ω i| ≤ K :=
    ae_bounded_of_growth (μ := Measure.dirac ()) (ℱ := unitFiltration) (F := halveMap)
      (α := harmonicStep) (w := fun _ _ _ => 0) (τ := fun _ _ t _ => t) (x := halveIterate)
      (v := unitWeight) (β := 1 / 2) (D := 1 / 2) (A := 0) (B := 0) (C := 2)
      mm_tc_halve_async (fun i j t ω => le_rfl) (stronglyMeasurable_unit _)
      (fun i t => stronglyMeasurable_unit _) (fun i t => stronglyMeasurable_unit _)
      (fun i j t => measurable_const) hF_meas
      (fun i t => mm_tc_centered_zero halveIterate i t)
      (Filter.Eventually.of_forall fun ω i t => harmonicStep_mem i t ω)
      (Filter.Eventually.of_forall fun ω i => harmonicStep_tendsto i ω)
      (Filter.Eventually.of_forall fun ω i n => harmonicStep_sq_le i ω n)
      (fun _ => one_pos) (by norm_num) (by norm_num) mm_tc_halve_growth
  have hconv : ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun t => halveIterate t ω) atTop (𝓝 (fun _ => 1)) :=
    ae_tendsto_of_monotone (μ := Measure.dirac ()) (ℱ := unitFiltration) (F := halveMap)
      (α := harmonicStep) (w := fun _ _ _ => 0) (τ := fun _ _ t _ => t) (x := halveIterate)
      (xstar := fun _ => 1) (A := 0) (B := 0) (C := 2) mm_tc_halve_async
      (fun i j t ω => le_rfl)
      (Filter.Eventually.of_forall fun ω i j => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun i t => stronglyMeasurable_unit _)
      (fun i t => stronglyMeasurable_unit _) (fun i j t => measurable_const)
      (fun i t => mm_tc_centered_zero halveIterate i t)
      (Filter.Eventually.of_forall fun ω i t => harmonicStep_mem i t ω)
      (Filter.Eventually.of_forall fun ω i => harmonicStep_tendsto i ω)
      (Filter.Eventually.of_forall fun ω i n => harmonicStep_sq_le i ω n)
      hmono hcont hfix huniq h4d hbdd
  exact ⟨hmono, hcont, hfix, huniq, h4d, hbdd, hconv⟩

private theorem mm_tb_pow34 :
    Tendsto (fun k => (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **Lemmas 4 and 5, upper sequence, on the halving map.** The sequence `U k = 1 + (3 / 4) ^ k`
satisfies the averaging recursion of the halving map, `F (U 0) = 3 / 2 ≤ U 1 = 7 / 4 ≤ U 0 = 2`,
and `U k` converges to the fixed point `1`. -/
theorem tM2_avg_upper (U : ℕ → Unit → ℝ) (hU : U = fun k _ => 1 + (3 / 4 : ℝ) ^ k) :
    (∀ k, U (k + 1) = fun i => (U k i + halveMap (U k) i) / 2) ∧
      halveMap (U 0) = (fun _ => 3 / 2) ∧ U 1 = (fun _ => 7 / 4) ∧ U 0 = (fun _ => 2) ∧
      halveMap (U 0) ≤ U 1 ∧ U 1 ≤ U 0 ∧ Tendsto U atTop (𝓝 (fun _ => 1)) := by
  have hrec : ∀ k, U (k + 1) = fun i => (U k i + halveMap (U k) i) / 2 := by
    intro k
    funext i
    simp only [hU, halveMap, pow_succ]
    ring
  have h2 : halveMap (U 0) = (fun _ => 3 / 2) := by
    funext i
    simp only [hU, halveMap, pow_zero]
    norm_num
  have h3 : U 1 = (fun _ => 7 / 4) := by
    funext i
    simp only [hU, pow_one]
    norm_num
  have h4 : U 0 = (fun _ => 2) := by
    funext i
    simp only [hU, pow_zero]
    norm_num
  have h5 : halveMap (U 0) ≤ U 1 := by
    rw [h2, h3]
    intro i
    change (3 / 2 : ℝ) ≤ 7 / 4
    norm_num
  have h6 : U 1 ≤ U 0 := by
    rw [h3, h4]
    intro i
    change (7 / 4 : ℝ) ≤ 2
    norm_num
  have h7 : Tendsto U atTop (𝓝 (fun _ => 1)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hadd := h1.add mm_tb_pow34
    rw [hU]
    simpa using hadd
  exact ⟨hrec, h2, h3, h4, h5, h6, h7⟩

/-- **Lemmas 4 and 5, lower sequence, on the halving map.** The sequence `L k = 1 - (3 / 4) ^ k`
satisfies the averaging recursion of the halving map, `L 0 = 0 ≤ L 1 = 1 / 4 ≤ F (L 0) = 1 / 2`,
and `L k` converges to the fixed point `1`. -/
theorem tM2_avg_lower (L : ℕ → Unit → ℝ) (hL : L = fun k _ => 1 - (3 / 4 : ℝ) ^ k) :
    (∀ k, L (k + 1) = fun i => (L k i + halveMap (L k) i) / 2) ∧
      halveMap (L 0) = (fun _ => 1 / 2) ∧ L 1 = (fun _ => 1 / 4) ∧ L 0 = (fun _ => 0) ∧
      L 0 ≤ L 1 ∧ L 1 ≤ halveMap (L 0) ∧ Tendsto L atTop (𝓝 (fun _ => 1)) := by
  have hrec : ∀ k, L (k + 1) = fun i => (L k i + halveMap (L k) i) / 2 := by
    intro k
    funext i
    simp only [hL, halveMap, pow_succ]
    ring
  have h2 : halveMap (L 0) = (fun _ => 1 / 2) := by
    funext i
    simp only [hL, halveMap, pow_zero]
    norm_num
  have h3 : L 1 = (fun _ => 1 / 4) := by
    funext i
    simp only [hL, pow_one]
    norm_num
  have h4 : L 0 = (fun _ => 0) := by
    funext i
    simp only [hL, pow_zero]
    norm_num
  have h5 : L 0 ≤ L 1 := by
    rw [h4, h3]
    intro i
    change (0 : ℝ) ≤ 1 / 4
    norm_num
  have h6 : L 1 ≤ halveMap (L 0) := by
    rw [h3, h2]
    intro i
    change (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  have h7 : Tendsto L atTop (𝓝 (fun _ => 1)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hsub := h1.sub mm_tb_pow34
    rw [hL]
    simpa using hsub
  exact ⟨hrec, h2, h3, h4, h5, h6, h7⟩

/-! ### Negative controls -/

/-- A linear map on three coordinates: `F y = y - (mean y / 2) • 1 + K y` with the rotation part
`K y = (y 2 - y 1, y 0 - y 2, y 1 - y 0)`. It shifts by `r / 2` under a shift by `r` and has the
unique fixed point `0`, but it is not monotone. -/
noncomputable def rotMap : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
  ![y 0 - (y 0 + y 1 + y 2) / 6 + (y 2 - y 1), y 1 - (y 0 + y 1 + y 2) / 6 + (y 0 - y 2),
    y 2 - (y 0 + y 1 + y 2) / 6 + (y 1 - y 0)]

/-- Its asynchronous iterate from `(1, -1, 0)` with harmonic steps, zero noise and no delays. -/
noncomputable def rotIterate : ℕ → Unit → Fin 3 → ℝ
  | 0, _ => ![1, -1, 0]
  | t + 1, ω => fun i =>
      rotIterate t ω i + harmonicStep i t ω * (rotMap (rotIterate t ω) i - rotIterate t ω i)

private theorem mm_tc_rot_c0 (y : Fin 3 → ℝ) :
    rotMap y 0 = y 0 - (y 0 + y 1 + y 2) / 6 + (y 2 - y 1) := by
  simp only [rotMap, Matrix.cons_val_zero]

private theorem mm_tc_rot_c1 (y : Fin 3 → ℝ) :
    rotMap y 1 = y 1 - (y 0 + y 1 + y 2) / 6 + (y 0 - y 2) := by
  simp only [rotMap, Matrix.cons_val_one, Matrix.cons_val_zero]

private theorem mm_tc_rot_c2 (y : Fin 3 → ℝ) :
    rotMap y 2 = y 2 - (y 0 + y 1 + y 2) / 6 + (y 1 - y 0) := by
  simp only [rotMap, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private theorem mm_tc_rot_iterate (t : ℕ) (ω : Unit) (i : Fin 3) :
    rotIterate (t + 1) ω i = rotIterate t ω i + harmonicStep i t ω *
      (rotMap (rotIterate t ω) i - rotIterate t ω i) := rfl

private theorem mm_tc_rot_async : IsAsyncIteration rotMap harmonicStep
    (fun _ _ _ => 0) (fun _ _ t _ => t) rotIterate := by
  intro t ω i
  have hdelay : delayedState rotIterate (fun _ _ t _ => t) i t ω = rotIterate t ω := rfl
  rw [mm_tc_rot_iterate t ω i, hdelay]
  ring

private theorem mm_tc_rot_cont : Continuous rotMap := by
  refine continuous_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · change Continuous fun y : Fin 3 → ℝ => rotMap y 0
    simp only [rotMap, Matrix.cons_val_zero]
    continuity
  · change Continuous fun y : Fin 3 → ℝ => rotMap y 1
    simp only [rotMap, Matrix.cons_val_one, Matrix.cons_val_zero]
    continuity
  · change Continuous fun y : Fin 3 → ℝ => rotMap y 2
    simp only [rotMap, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    continuity

private theorem mm_tc_rot_fix : rotMap 0 = 0 := by
  funext i
  fin_cases i
  · change rotMap 0 0 = (0 : Fin 3 → ℝ) 0
    simp only [rotMap, Pi.zero_apply, Matrix.cons_val_zero]
    norm_num
  · change rotMap 0 1 = (0 : Fin 3 → ℝ) 1
    simp only [rotMap, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  · change rotMap 0 2 = (0 : Fin 3 → ℝ) 2
    simp only [rotMap, Pi.zero_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num

private theorem mm_tc_rot_uniq (y : Fin 3 → ℝ) (hy : rotMap y = y) : y = 0 := by
  have h0 : y 0 - (y 0 + y 1 + y 2) / 6 + (y 2 - y 1) = y 0 := by
    have h := congrFun hy 0
    rwa [mm_tc_rot_c0 y] at h
  have h1 : y 1 - (y 0 + y 1 + y 2) / 6 + (y 0 - y 2) = y 1 := by
    have h := congrFun hy 1
    rwa [mm_tc_rot_c1 y] at h
  have h2 : y 2 - (y 0 + y 1 + y 2) / 6 + (y 1 - y 0) = y 2 := by
    have h := congrFun hy 2
    rwa [mm_tc_rot_c2 y] at h
  funext i
  fin_cases i
  · change y 0 = 0
    linarith
  · change y 1 = 0
    linarith
  · change y 2 = 0
    linarith

private theorem mm_tc_rot_add_const (y : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    rotMap (fun j => y j + c) i = rotMap y i + c / 2 := by
  fin_cases i
  · change rotMap (fun j => y j + c) 0 = rotMap y 0 + c / 2
    have e1 : rotMap (fun j => y j + c) 0
        = (y 0 + c) - ((y 0 + c) + (y 1 + c) + (y 2 + c)) / 6 +
          ((y 2 + c) - (y 1 + c)) :=
      mm_tc_rot_c0 _
    have e2 : rotMap y 0 = y 0 - (y 0 + y 1 + y 2) / 6 + (y 2 - y 1) :=
      mm_tc_rot_c0 _
    rw [e1, e2]
    ring
  · change rotMap (fun j => y j + c) 1 = rotMap y 1 + c / 2
    have e1 : rotMap (fun j => y j + c) 1
        = (y 1 + c) - ((y 0 + c) + (y 1 + c) + (y 2 + c)) / 6 +
          ((y 0 + c) - (y 2 + c)) :=
      mm_tc_rot_c1 _
    have e2 : rotMap y 1 = y 1 - (y 0 + y 1 + y 2) / 6 + (y 0 - y 2) :=
      mm_tc_rot_c1 _
    rw [e1, e2]
    ring
  · change rotMap (fun j => y j + c) 2 = rotMap y 2 + c / 2
    have e1 : rotMap (fun j => y j + c) 2
        = (y 2 + c) - ((y 0 + c) + (y 1 + c) + (y 2 + c)) / 6 +
          ((y 1 + c) - (y 0 + c)) :=
      mm_tc_rot_c2 _
    have e2 : rotMap y 2 = y 2 - (y 0 + y 1 + y 2) / 6 + (y 1 - y 0) :=
      mm_tc_rot_c2 _
    rw [e1, e2]
    ring

private theorem mm_tc_rot_4d (y : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) :
    (fun i => rotMap y i - r) ≤ rotMap (fun i => y i - r) ∧
      rotMap (fun i => y i - r) ≤ rotMap (fun i => y i + r) ∧
      rotMap (fun i => y i + r) ≤ fun i => rotMap y i + r := by
  have hsub : (fun i => y i - r) = fun j => y j + -r := by
    funext j
    ring
  rw [hsub]
  refine ⟨?_, ?_, ?_⟩ <;> intro i
  · have e := mm_tc_rot_add_const y (-r) i
    rw [e]
    change rotMap y i - r ≤ rotMap y i + -r / 2
    linarith
  · have e := mm_tc_rot_add_const y (-r) i
    have e' := mm_tc_rot_add_const y r i
    rw [e, e']
    linarith
  · have e' := mm_tc_rot_add_const y r i
    rw [e']
    change rotMap y i + r / 2 ≤ rotMap y i + r
    linarith

private theorem mm_tc_rot_sum_zero (t : ℕ) :
    rotIterate t () 0 + rotIterate t () 1 + rotIterate t () 2 = 0 := by
  induction t with
  | zero =>
    have hb : rotIterate 0 () = ![1, -1, 0] := rfl
    rw [hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  | succ t ih =>
    have hu0 := mm_tc_rot_iterate t () 0
    have hu1 := mm_tc_rot_iterate t () 1
    have hu2 := mm_tc_rot_iterate t () 2
    rw [hu0, hu1, hu2]
    have ha0 : harmonicStep (0 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
    have ha1 : harmonicStep (1 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
    have ha2 : harmonicStep (2 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
    rw [ha0, ha1, ha2]
    have hr0 := mm_tc_rot_c0 (rotIterate t ())
    have hr1 := mm_tc_rot_c1 (rotIterate t ())
    have hr2 := mm_tc_rot_c2 (rotIterate t ())
    have hdiff : (rotMap (rotIterate t ()) 0 - rotIterate t () 0) +
        (rotMap (rotIterate t ()) 1 - rotIterate t () 1) +
        (rotMap (rotIterate t ()) 2 - rotIterate t () 2) = 0 := by
      rw [hr0, hr1, hr2]
      linarith
    linear_combination (1 / ((t : ℝ) + 1)) * hdiff + ih

private theorem mm_tc_rot_norm_step (t : ℕ) :
    (rotIterate (t + 1) () 0) ^ 2 + (rotIterate (t + 1) () 1) ^ 2 +
        (rotIterate (t + 1) () 2) ^ 2
      = (1 + 3 * (1 / ((t : ℝ) + 1)) ^ 2) *
        ((rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
          (rotIterate t () 2) ^ 2) := by
  have hu0 := mm_tc_rot_iterate t () 0
  have hu1 := mm_tc_rot_iterate t () 1
  have hu2 := mm_tc_rot_iterate t () 2
  rw [hu0, hu1, hu2]
  have ha0 : harmonicStep (0 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
  have ha1 : harmonicStep (1 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
  have ha2 : harmonicStep (2 : Fin 3) t () = 1 / ((t : ℝ) + 1) := rfl
  rw [ha0, ha1, ha2]
  have hr0 := mm_tc_rot_c0 (rotIterate t ())
  have hr1 := mm_tc_rot_c1 (rotIterate t ())
  have hr2 := mm_tc_rot_c2 (rotIterate t ())
  rw [hr0, hr1, hr2]
  have hS := mm_tc_rot_sum_zero t
  have hS2 : (rotIterate t () 0 + rotIterate t () 1 + rotIterate t () 2) ^ 2 = 0 := by
    rw [hS]
    norm_num
  linear_combination (-(1 / ((t : ℝ) + 1)) / 3 -
    11 * (1 / ((t : ℝ) + 1)) ^ 2 / 12) * hS2

private theorem mm_tc_rot_lower (t : ℕ) :
    2 ≤ (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
      (rotIterate t () 2) ^ 2 := by
  induction t with
  | zero =>
    have hb : rotIterate 0 () = ![1, -1, 0] := rfl
    rw [hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  | succ t ih =>
    have hrec := mm_tc_rot_norm_step t
    have hE0 : 0 ≤ (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
        (rotIterate t () 2) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    rw [hrec]
    nlinarith [hE0, sq_nonneg (1 / ((t : ℝ) + 1)), ih]

private theorem mm_tc_rot_upper (t : ℕ) :
    (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
      (rotIterate t () 2) ^ 2 ≤ 2 * Real.exp 6 := by
  have hmain : ∀ t : ℕ, (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
      (rotIterate t () 2) ^ 2 ≤
      2 * Real.exp (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2) := by
    intro t
    induction t with
    | zero =>
      have hb : rotIterate 0 () = ![1, -1, 0] := rfl
      rw [hb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Finset.sum_range_zero, Real.exp_zero]
      norm_num
    | succ t ih =>
      have hrec := mm_tc_rot_norm_step t
      have hE0 : 0 ≤ (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
          (rotIterate t () 2) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      have h1a : (1 : ℝ) + 3 * (1 / ((t : ℝ) + 1)) ^ 2 ≤
          Real.exp (3 * (1 / ((t : ℝ) + 1)) ^ 2) := by
        have h := Real.add_one_le_exp (3 * (1 / ((t : ℝ) + 1)) ^ 2)
        linarith
      have hmul := mul_le_mul h1a ih hE0 (Real.exp_nonneg _)
      have hsum : (∑ s ∈ Finset.range (t + 1), 3 * (1 / ((s : ℝ) + 1)) ^ 2)
          = (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2) +
            3 * (1 / ((t : ℝ) + 1)) ^ 2 := by
        rw [Finset.sum_range_succ]
      rw [hrec, hsum, Real.exp_add]
      exact hmul.trans_eq (by ring)
  have hsum2 : (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2) ≤ 6 := by
    have h2 := harmonicStep_sq_le (ι := Fin 3) (Ω := Unit) 0 () t
    have heq : (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2)
        = 3 * (∑ s ∈ Finset.range t, harmonicStep (0 : Fin 3) s () ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hh : harmonicStep (0 : Fin 3) s () = 1 / ((s : ℝ) + 1) := rfl
      rw [hh]
    rw [heq]
    linarith
  have hexp : Real.exp (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2) ≤
      Real.exp 6 :=
    Real.exp_le_exp.mpr hsum2
  have h := hmain t
  have h2e : 2 * Real.exp (∑ s ∈ Finset.range t, 3 * (1 / ((s : ℝ) + 1)) ^ 2) ≤
      2 * Real.exp 6 := by
    linarith [hexp]
  exact h.trans h2e

private theorem mm_tc_rot_bdd :
    ∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t i, |rotIterate t ω i| ≤ K := by
  refine Filter.Eventually.of_forall (fun ω => ?_)
  cases ω
  refine ⟨2 * Real.exp 6 + 1, fun t i => ?_⟩
  have hE := mm_tc_rot_upper t
  have hcomp : (rotIterate t () i) ^ 2 ≤ (rotIterate t () 0) ^ 2 +
      (rotIterate t () 1) ^ 2 + (rotIterate t () 2) ^ 2 := by
    have h : (rotIterate t () i) ^ 2 ≤
        ∑ j ∈ (Finset.univ : Finset (Fin 3)), (rotIterate t () j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rwa [Fin.sum_univ_three] at h
  have hsq : (rotIterate t () i) ^ 2 ≤ (2 * Real.exp 6 + 1) ^ 2 := by
    have hM : (2 : ℝ) * Real.exp 6 ≤ (2 * Real.exp 6 + 1) ^ 2 := by
      nlinarith [Real.exp_nonneg (6 : ℝ), sq_nonneg (2 * Real.exp 6 : ℝ)]
    linarith
  exact abs_le_of_sq_le_sq hsq (by positivity)

private theorem mm_tc_rot_nonconv :
    ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => rotIterate t ω) atTop (𝓝 0)) := by
  intro h
  rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure] at h
  have hf : Continuous fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    continuity
  have hE : Tendsto (fun t => (rotIterate t () 0) ^ 2 + (rotIterate t () 1) ^ 2 +
      (rotIterate t () 2) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) :=
    (hf.tendsto 0).comp h
  have h2le := ge_of_tendsto hE (Filter.Eventually.of_forall fun t => mm_tc_rot_lower t)
  norm_num at h2le

private theorem mm_tc_rot_nonmono : ¬ Monotone rotMap := by
  intro hmono
  have hle : (0 : Fin 3 → ℝ) ≤ ![1, 0, 0] := by
    intro i
    fin_cases i
    · change (0 : Fin 3 → ℝ) 0 ≤ ![1, 0, 0] 0
      simp only [Pi.zero_apply, Matrix.cons_val_zero]
      norm_num
    · change (0 : Fin 3 → ℝ) 1 ≤ ![1, 0, 0] 1
      simp only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    · change (0 : Fin 3 → ℝ) 2 ≤ ![1, 0, 0] 2
      simp only [Pi.zero_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
  have h := hmono hle
  have h2 := h 2
  have e0 : rotMap (0 : Fin 3 → ℝ) 2 = 0 := by
    rw [mm_tc_rot_c2]
    simp only [Pi.zero_apply]
    norm_num
  have e1 : rotMap ![1, 0, 0] 2 = -7 / 6 := by
    rw [mm_tc_rot_c2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  rw [e0, e1] at h2
  norm_num at h2

/-- **Monotonicity is necessary.** On three coordinates, `rotMap` with harmonic steps, zero noise
and no delays meets the update, the delay bound, Assumption 1, the measurability, noise and step
hypotheses of Theorem 2 (with `A = B = 0`, `C = 2`), continuity, the unique fixed point `0`,
Assumption 4(d) and boundedness, but it is not monotone, and the iterates do not converge to
`0`. -/
theorem monotoneMap_needs_monotone :
    IsAsyncIteration rotMap (harmonicStep (ι := Fin 3) (Ω := Unit)) (fun _ _ _ => 0)
        (fun _ _ t _ => t) rotIterate ∧
      (∀ i j t ω, (fun _ _ t _ => t : Fin 3 → Fin 3 → ℕ → Unit → ℕ) i j t ω ≤ t) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i j : Fin 3),
        Tendsto (fun t => (fun _ _ t _ => t : Fin 3 → Fin 3 → ℕ → Unit → ℕ) i j t ω)
          atTop atTop) ∧
      StronglyMeasurable[unitFiltration 0] (rotIterate 0) ∧
      (∀ (i : Fin 3) (t : ℕ), StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => 0 : Fin 3 → ℕ → Unit → ℝ) i t)) ∧
      (∀ i : Fin 3, StronglyAdapted unitFiltration (harmonicStep (Ω := Unit) i)) ∧
      (∀ (i j : Fin 3) (t : ℕ), Measurable[unitFiltration t]
        ((fun _ _ t _ => t : Fin 3 → Fin 3 → ℕ → Unit → ℕ) i j t)) ∧
      (∀ (i : Fin 3) (t : ℕ), IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => 0 : Fin 3 → ℕ → Unit → ℝ) i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => rotIterate s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Fin 3) t,
        harmonicStep (Ω := Unit) i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Fin 3),
        Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Fin 3) n,
        ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω ^ 2 ≤ 2) ∧
      Continuous rotMap ∧ rotMap 0 = 0 ∧ (∀ y, rotMap y = y → y = 0) ∧
      (∀ y r, 0 < r → (fun i => rotMap y i - r) ≤ rotMap (fun i => y i - r) ∧
        rotMap (fun i => y i - r) ≤ rotMap (fun i => y i + r) ∧
        rotMap (fun i => y i + r) ≤ fun i => rotMap y i + r) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t i, |rotIterate t ω i| ≤ K) ∧
      ¬ Monotone rotMap ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => rotIterate t ω) atTop (𝓝 0)) := by
  exact ⟨mm_tc_rot_async, (fun i j t ω => le_rfl),
    (Filter.Eventually.of_forall fun ω i j => Filter.tendsto_id),
    (stronglyMeasurable_unit _), (fun i t => stronglyMeasurable_unit _),
    (fun i t => stronglyMeasurable_unit _), (fun i j t => measurable_const),
    (fun i t => mm_tc_centered_zero rotIterate i t),
    (Filter.Eventually.of_forall fun ω i t => harmonicStep_mem i t ω),
    (Filter.Eventually.of_forall fun ω i => harmonicStep_tendsto i ω),
    (Filter.Eventually.of_forall fun ω i n => harmonicStep_sq_le i ω n),
    mm_tc_rot_cont, mm_tc_rot_fix, mm_tc_rot_uniq, mm_tc_rot_4d,
    mm_tc_rot_bdd, mm_tc_rot_nonmono, mm_tc_rot_nonconv⟩

private theorem mm_tb_ae_dirac {p : Unit → Prop} (hp : p ()) :
    ∀ᵐ ω ∂(Measure.dirac ()), p ω := by
  refine mem_ae_iff.mpr ?_
  have hempty : {ω : Unit | p ω}ᶜ = ∅ := by
    ext ω
    cases ω
    simp [hp]
  rw [hempty, measure_empty]

private theorem mm_tb_of_ae_dirac {p : Unit → Prop} :
    (∀ᵐ ω ∂(Measure.dirac ()), p ω) → p () := by
  intro h
  by_contra hn
  have h0 : (Measure.dirac ()) {ω : Unit | p ω}ᶜ = 0 := mem_ae_iff.mp h
  have huniv : {ω : Unit | p ω}ᶜ = Set.univ := by
    ext ω
    cases ω
    simp [hn]
  rw [huniv] at h0
  simp at h0

private theorem mm_tb_measurable_unit {m : MeasurableSpace Unit}
    {β : Type*} [MeasurableSpace β] (f : Unit → β) :
    Measurable[m] f := by
  intro s _
  cases Classical.em (f () ∈ s) with
  | inl h =>
    have hunion : f ⁻¹' s = Set.univ := by
      ext u
      cases u
      simp [h]
    rw [hunion]
    exact MeasurableSet.univ
  | inr h =>
    have hempty : f ⁻¹' s = ∅ := by
      ext u
      cases u
      simp [h]
    rw [hempty]
    exact MeasurableSet.empty

/-- **Uniqueness of the fixed point is necessary.** The identity map with harmonic steps, zero
noise and no delays meets the update, the delay bound, Assumption 1, the measurability, noise
and step hypotheses of Theorem 2 (with `A = B = 0`, `C = 2`), monotonicity, continuity, the fixed
point `0`, Assumption 4(d) and boundedness; `0` is not its only fixed point, and the constant
iterate `1` does not converge to `0`. -/
theorem monotoneMap_needs_unique :
    IsAsyncIteration (fun y => y) (harmonicStep (ι := Unit) (Ω := Unit))
        (fun _ _ _ => 0) (fun _ _ t _ => t) (fun _ _ _ => 1) ∧
      (∀ i j t ω, (fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t ω ≤ t) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i j : Unit),
        Tendsto (fun t => (fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t ω)
          atTop atTop) ∧
      StronglyMeasurable[unitFiltration 0] ((fun _ _ _ => 1 : ℕ → Unit → Unit → ℝ) 0) ∧
      (∀ (i : Unit) (t : ℕ), StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)) ∧
      (∀ i : Unit, StronglyAdapted unitFiltration (harmonicStep (Ω := Unit) i)) ∧
      (∀ (i j : Unit) (t : ℕ), Measurable[unitFiltration t]
        ((fun _ _ t _ => t : Unit → Unit → ℕ → Unit → ℕ) i j t)) ∧
      (∀ (i : Unit) (t : ℕ), IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)
        fun ω => 0 + 0 * runMax (fun _ => 1)
          (fun s => (fun _ _ _ => 1 : ℕ → Unit → Unit → ℝ) s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) t,
        harmonicStep (Ω := Unit) i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit),
        Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) n,
        ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω ^ 2 ≤ 2) ∧
      Monotone (fun y => y : (Unit → ℝ) → Unit → ℝ) ∧
      Continuous (fun y => y : (Unit → ℝ) → Unit → ℝ) ∧
      (fun y => y : (Unit → ℝ) → Unit → ℝ) 0 = 0 ∧
      (∀ (y : Unit → ℝ) r, 0 < r → (fun i => y i - r) ≤ (fun i => y i - r) ∧
        (fun i => y i - r) ≤ (fun i => y i + r) ∧ (fun i => y i + r) ≤ fun i => y i + r) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t (i : Unit),
        |(fun _ _ _ => 1 : ℕ → Unit → Unit → ℝ) t ω i| ≤ K) ∧
      ¬ (∀ y, (fun y => y : (Unit → ℝ) → Unit → ℝ) y = y → y = 0) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()),
        Tendsto (fun t => (fun _ _ _ => 1 : ℕ → Unit → Unit → ℝ) t ω) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _
    simp [delayedState]
  · intro _ _ t _
    exact le_rfl
  · exact mm_tb_ae_dirac (fun _ _ => tendsto_id)
  · exact stronglyMeasurable_unit _
  · intro _ _
    exact stronglyMeasurable_unit _
  · intro _ _
    exact stronglyMeasurable_unit _
  · intro _ _ _
    exact mm_tb_measurable_unit _
  · intro _ _
    exact sa_t_centered_zero (fun ω => by simp)
  · exact mm_tb_ae_dirac (fun i t => harmonicStep_mem i t ())
  · exact mm_tb_ae_dirac (fun i => harmonicStep_tendsto i ())
  · exact mm_tb_ae_dirac (fun i n => harmonicStep_sq_le i () n)
  · exact monotone_id
  · exact continuous_id
  · rfl
  · intro y r hr
    refine ⟨le_rfl, ?_, le_rfl⟩
    intro i
    change y i - r ≤ y i + r
    linarith
  · exact mm_tb_ae_dirac ⟨1, fun t i => by simp⟩
  · intro h
    have h1 := h (fun _ => (1 : ℝ)) rfl
    have h2 := congrFun h1 ()
    simp only [Pi.zero_apply] at h2
    norm_num at h2
  · intro h
    have h2 := mm_tb_of_ae_dirac h
    have h1 : Tendsto (fun _ : ℕ => (fun _ : Unit => (1 : ℝ))) atTop
        (𝓝 (fun _ : Unit => (1 : ℝ))) :=
      tendsto_const_nhds
    have heq := tendsto_nhds_unique h2 h1
    have h3 := congrFun heq ()
    simp only [Pi.zero_apply] at h3
    norm_num at h3

/-- **Assumption 1 is necessary.** With every delayed index `0`, the halving-toward-`0` map, zero
noise and harmonic steps meet the update, the delay bound, the measurability, noise and step
hypotheses of Theorem 2 (with `A = B = 0`, `C = 2`), Assumption 4 (monotone, continuous, unique
fixed point `0`, and the shift property) and boundedness, the delayed indices do not tend to
infinity, and the iterates do not converge to `0`. -/
theorem monotoneMap_needs_delay_limit :
    IsAsyncIteration (fun y i => y i / 2) (harmonicStep (ι := Unit) (Ω := Unit))
        (fun _ _ _ => 0) (fun _ _ _ _ => 0) stuckIterate ∧
      (∀ i j t ω, (fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t ω ≤ t) ∧
      StronglyMeasurable[unitFiltration 0] (stuckIterate 0) ∧
      (∀ (i : Unit) (t : ℕ), StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)) ∧
      (∀ i : Unit, StronglyAdapted unitFiltration (harmonicStep (Ω := Unit) i)) ∧
      (∀ (i j : Unit) (t : ℕ), Measurable[unitFiltration t]
        ((fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t)) ∧
      (∀ (i : Unit) (t : ℕ), IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => 0 : Unit → ℕ → Unit → ℝ) i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => stuckIterate s ω) t ^ 2) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) t,
        harmonicStep (Ω := Unit) i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit),
        Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i : Unit) n,
        ∑ t ∈ Finset.range n, harmonicStep (Ω := Unit) i t ω ^ 2 ≤ 2) ∧
      Monotone (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ) ∧
      Continuous (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ) ∧
      (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ) 0 = 0 ∧
      (∀ y, (fun y i => y i / 2 : (Unit → ℝ) → Unit → ℝ) y = y → y = 0) ∧
      (∀ (y : Unit → ℝ) r, 0 < r → (fun i => y i / 2 - r) ≤ (fun i => (y i - r) / 2) ∧
        (fun i => (y i - r) / 2) ≤ (fun i => (y i + r) / 2) ∧
        (fun i => (y i + r) / 2) ≤ fun i => y i / 2 + r) ∧
      (∀ᵐ ω ∂(Measure.dirac ()), ∃ K, ∀ t i, |stuckIterate t ω i| ≤ K) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), ∀ (i j : Unit),
        Tendsto (fun t => (fun _ _ _ _ => 0 : Unit → Unit → ℕ → Unit → ℕ) i j t ω) atTop atTop) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun t => stuckIterate t ω) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    cases Decidable.em (t = 0) with
    | inl ht =>
      subst ht
      have hs1 : stuckIterate (0 + 1) ω i = 1 / 2 := by
        change (if (0 + 1 : ℕ) = 0 then (1 : ℝ) else 1 / 2) = 1 / 2
        rw [ite_eq_right (by omega)]
      have hs0 : stuckIterate 0 ω i = 1 := by
        change (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / 2) = 1
        rw [ite_eq_left rfl]
      have hdel : delayedState stuckIterate (fun _ _ _ _ => (0 : ℕ)) i 0 ω =
          fun _ => 1 := by
        funext j
        change stuckIterate 0 ω j = 1
        change (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / 2) = 1
        rw [ite_eq_left rfl]
      have hh : harmonicStep i 0 ω = 1 := by
        simp only [harmonicStep]
        norm_num
      have hF : (fun y i => y i / 2) (fun _ => (1 : ℝ)) i = 1 / 2 := rfl
      have hw : (fun _ _ _ => (0 : ℝ)) i 0 ω = 0 := rfl
      rw [hs1, hs0, hdel, hh, hF, hw]
      ring
    | inr ht =>
      have hs1 : stuckIterate (t + 1) ω i = 1 / 2 := by
        change (if t + 1 = 0 then (1 : ℝ) else 1 / 2) = 1 / 2
        rw [ite_eq_right (by omega)]
      have hs0 : stuckIterate t ω i = 1 / 2 := by
        change (if t = 0 then (1 : ℝ) else 1 / 2) = 1 / 2
        rw [ite_eq_right ht]
      have hdel : delayedState stuckIterate (fun _ _ _ _ => (0 : ℕ)) i t ω =
          fun _ => 1 := by
        funext j
        change stuckIterate 0 ω j = 1
        change (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / 2) = 1
        rw [ite_eq_left rfl]
      have hF : (fun y i => y i / 2) (fun _ => (1 : ℝ)) i = 1 / 2 := rfl
      have hw : (fun _ _ _ => (0 : ℝ)) i t ω = 0 := rfl
      rw [hs1, hs0, hdel, hF, hw]
      ring
  · intro _ _ t _
    exact Nat.zero_le t
  · exact stronglyMeasurable_unit _
  · intro _ _
    exact stronglyMeasurable_unit _
  · intro _ _
    exact stronglyMeasurable_unit _
  · intro _ _ _
    exact mm_tb_measurable_unit _
  · intro _ _
    exact sa_t_centered_zero (fun ω => by simp)
  · exact mm_tb_ae_dirac (fun i t => harmonicStep_mem i t ())
  · exact mm_tb_ae_dirac (fun i => harmonicStep_tendsto i ())
  · exact mm_tb_ae_dirac (fun i n => harmonicStep_sq_le i () n)
  · intro a b h i
    change a i / 2 ≤ b i / 2
    have hai := h i
    linarith
  · exact continuous_pi_iff.mpr fun i => (continuous_apply i).div_const 2
  · funext i
    simp
  · intro y h
    funext i
    have hi : y i / 2 = y i := congrFun h i
    have hz : y i = 0 := by linarith
    simpa using hz
  · intro y r hr
    have g1 : (fun i => y i / 2 - r) ≤ (fun i => (y i - r) / 2) := by
      intro i
      change y i / 2 - r ≤ (y i - r) / 2
      linarith
    have g2 : (fun i => (y i - r) / 2) ≤ (fun i => (y i + r) / 2) := by
      intro i
      change (y i - r) / 2 ≤ (y i + r) / 2
      linarith
    have g3 : (fun i => (y i + r) / 2) ≤ fun i => y i / 2 + r := by
      intro i
      change (y i + r) / 2 ≤ y i / 2 + r
      linarith
    exact ⟨g1, g2, g3⟩
  · have hstuck : ∀ (t : ℕ) (i : Unit), |stuckIterate t () i| ≤ 1 := by
      intro t i
      change |(if t = 0 then (1 : ℝ) else 1 / 2)| ≤ 1
      split_ifs <;> norm_num
    exact mm_tb_ae_dirac ⟨1, hstuck⟩
  · intro h
    have h2 := mm_tb_of_ae_dirac h
    have h3 := h2 () ()
    have hev := h3.eventually (Filter.eventually_ge_atTop (1 : ℕ))
    obtain ⟨_, ht⟩ := hev.exists
    have ht0 : (1 : ℕ) ≤ 0 := ht
    omega
  · intro h
    have h2 := mm_tb_of_ae_dirac h
    have hlim : Tendsto (fun t => stuckIterate t ()) atTop
        (𝓝 (fun _ => (1 / 2 : ℝ))) := by
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht => ?_
      funext i
      change (if t = 0 then (1 : ℝ) else 1 / 2) = 1 / 2
      rw [ite_eq_right (by omega)]
    have heq := tendsto_nhds_unique h2 hlim
    have h3 := congrFun heq ()
    simp only [Pi.zero_apply] at h3
    norm_num at h3

/-- **Square-summable steps are necessary.** From the boundary example: on the space of coin
sequences there are a probability measure, a filtration and a model on one coordinate meeting
every hypothesis of Theorem 2 except the square-summability of the steps (with `A = 1`, `B = 0`,
fixed point `0`), whose iterates do not converge to `0` almost surely. -/
theorem tB1_not_ae_tendsto :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (F : (Unit → ℝ) → Unit → ℝ) (α w : Unit → ℕ → (ℕ → Bool) → ℝ)
      (τ : Unit → Unit → ℕ → (ℕ → Bool) → ℕ) (x : ℕ → (ℕ → Bool) → Unit → ℝ),
      IsProbabilityMeasure μ ∧ IsAsyncIteration F α w τ x ∧ (∀ i j t ω, τ i j t ω ≤ t) ∧
      (∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop) ∧
      StronglyMeasurable[ℱ 0] (x 0) ∧ (∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t)) ∧
      (∀ i, StronglyAdapted ℱ (α i)) ∧ (∀ i j t, Measurable[ℱ t] (τ i j t)) ∧
      (∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
        fun ω => 1 + 0 * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop) ∧
      Monotone F ∧ Continuous F ∧ F 0 = 0 ∧ (∀ y, F y = y → y = 0) ∧
      (∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
        F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
        F (fun i => y i + r) ≤ fun i => F y i + r) ∧
      (∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 0)) := by
  obtain ⟨μ, ℱ, F, α, w, τ, x, hprob, hx, hτle, hτlim, hx0, hwmeas, hαad,
    hτmeas, hw, hα01, hαdiv, _hnosq, hmono, hcont, hfix, huniq, h4d, hbdd,
    hnotev, _hnotaall⟩ := exists_isAsyncIteration_bounded_not_tendsto
  refine ⟨μ, ℱ, F, α, w, τ, x, hprob, hx, hτle, hτlim, hx0, hwmeas, hαad,
    hτmeas, hw, hα01, hαdiv, hmono, hcont, hfix, huniq, h4d, hbdd, ?_⟩
  intro hae
  have hfalse : ∀ᵐ ω ∂μ, False := hae.mono (fun ω hP => hnotev ω hP)
  have h0 : μ {ω : (ℕ → Bool) | False}ᶜ = 0 := mem_ae_iff.mp hfalse
  have huniv : {ω : (ℕ → Bool) | False}ᶜ = Set.univ := by
    ext ω
    simp
  rw [huniv, hprob.measure_univ] at h0
  exact one_ne_zero h0

/-! ### Consumer shape -/

open Cslib.Algorithms.Lean.MarkovDecision

/-- **Q-learning consumer fit.** Theorem 2 instantiated at the Q-form operator: under its
hypotheses with `F = qBellman M γ` for a stochastic model and `0 ≤ γ < 1`, with almost surely
bounded iterates, the existing Q-form lemmas fill every slot of Assumption 4 and the iterates
converge almost surely to `optimalQ`. -/
theorem tC6_qlearning_monotone {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} {α w : S × A → ℕ → Ω → ℝ} {τ : S × A → S × A → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S × A → ℝ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce)
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  refine ae_tendsto_of_monotone hx hτ_le hτ_lim hx0 hw_meas hα_adapted
    hτ_meas hw hα01 hα_div hα_sq (qBellman_mono hM hγ0)
    (continuous_qBellman M γ) (qBellman_optimalQ hM hγ0 hγ1)
    (fun y hy => eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 hy) ?_ hbdd
  intro y r hr
  have s1 : (fun i => y i - r) = fun p => y p + -r := by
    funext p
    show y p - r = y p + -r
    ring
  have e1 : qBellman M γ (fun p => y p + -r) =
      fun p => qBellman M γ y p + γ * -r :=
    qBellman_add_const hM y (-r)
  have e2 : qBellman M γ (fun p => y p + r) =
      fun p => qBellman M γ y p + γ * r :=
    qBellman_add_const hM y r
  rw [s1, e1, e2]
  have hgr : γ * r ≤ r := by
    have h := mul_le_mul_of_nonneg_right hγ1.le hr.le
    simpa using h
  have hpos : 0 ≤ γ * r := mul_nonneg hγ0 hr.le
  have hneg : γ * -r = -(γ * r) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change qBellman M γ y i - r ≤ qBellman M γ y i + γ * -r
    linarith [hgr, hneg]
  · intro i
    change qBellman M γ y i + γ * -r ≤ qBellman M γ y i + γ * r
    linarith [hpos, hneg]
  · intro i
    change qBellman M γ y i + γ * r ≤ qBellman M γ y i + r
    linarith [hgr]

#print axioms apply_le_succ_le_of_avg
#print axioms le_succ_le_apply_of_avg
#print axioms tendsto_of_avg_of_apply_le
#print axioms tendsto_of_avg_of_le_apply
#print axioms le_add_restart_of_monotone
#print axioms add_restart_le_of_monotone
#print axioms order_box_step
#print axioms tendsto_of_monotone_of_restart_tail
#print axioms ae_tendsto_of_monotone
#print axioms exists_isAsyncIteration_bounded_not_tendsto

end Cslib.MachineLearning.MonotoneMapTests
