/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.ScaledIterate
import Mathlib.Analysis.PSeries

/-!
# Almost-sure boundedness of asynchronous stochastic approximation

Tsitsiklis (1994), Theorem 1 (p. 189) and the end of its proof (p. 192): for the asynchronous
update with nonfuture reads, Assumption 2 (measurability, and the noise contract `IsCenteredNoise`
with the envelope `A + B * M₁(t) ^ 2`), steps in `[0, 1]`, Assumption 3 and Assumption 6 (the
growth bound (9) with positive weights `v` and `0 ≤ β < 1`), the iterates are bounded almost
surely. As in `ae_scaledIterate`, the iteration map is assumed Borel measurable. The source also
lists Assumption 1 (`τ i j t → ∞`) among the hypotheses of Theorem 1; its proof does not use it,
and it is not assumed here.

The proof combines `ae_scaledIterate` with two deterministic facts about the box radius: when the
running maximum `M` is unbounded, every time is followed by a start `t₀` with `M(t₀) ≤ G(t₀)`
(eq. (14) at the growth times of `G`), and once `G` stops changing, eq. (13) bounds `M`.

`exists_isAsyncIteration_not_ae_bounded` shows that Assumption 6 cannot be dropped: there exist
an iteration map, steps, noise, delays and iterates satisfying the update, Assumption 1 and every
other hypothesis, whose map meets the inequality of Assumption 6 with `β = 1` for every positive
weight vector but with no positive weights, `β < 1` and `D`, and whose iterates are not almost
surely bounded. The proof's witness is translation by one in every coordinate, without noise or
delays and with the steps `1 / (t + 1)`; that example is not in the source, and it is not recorded
in the statement.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

namespace Cslib.MachineLearning.StochasticApproximation.Boundedness

variable {Ω ι : Type*}

section Box

variable {G₀ ε : ℝ}

/-- For `G₀ > 0` and `ε > 0`, if `M` is unbounded above, then every time `T` is followed by a
start `t₀ ≥ T` with `M t₀ ≤ G(t₀)`: eq. (14) at the growth times of the box radius, which recur
by `frequently_boxRadius_lt_succ`. -/
theorem exists_ge_le_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ}
    (hM : ¬BddAbove (Set.range M)) (T : ℕ) :
    ∃ t₀ ≥ T, M t₀ ≤ boxRadius G₀ ε M t₀ := by
  have hfreq := frequently_boxRadius_lt_succ hG₀ hε hM
  have hev : ∀ᶠ t in atTop, T ≤ t := Filter.eventually_ge_atTop T
  obtain ⟨t, ht_lt, ht_ge⟩ := (hfreq.and_eventually hev).exists
  exact ⟨t + 1, ht_ge.trans (Nat.le_succ t),
    le_boxRadius_of_lt hG₀ hε ht_lt⟩

/-- For `G₀ > 0` and `ε > 0`, if the box radius is constant from time `t₀` on, then
`M t ≤ (1 + ε) G(t₀)` at every time `t` (eq. (13) and monotonicity of the box radius). -/
theorem le_one_add_mul_boxRadius_of_forall_eq (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ}
    {t₀ : ℕ} (hG : ∀ n, boxRadius G₀ ε M (t₀ + n) = boxRadius G₀ ε M t₀) (t : ℕ) :
    M t ≤ (1 + ε) * boxRadius G₀ ε M t₀ := by
  have hMt := le_one_add_mul_boxRadius hG₀ hε M t
  have hle : boxRadius G₀ ε M t ≤ boxRadius G₀ ε M t₀ := by
    rcases le_total t t₀ with h | h
    · exact monotone_boxRadius hG₀ hε M h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact le_of_eq (hG k)
  have hnonneg : (0 : ℝ) ≤ 1 + ε := by linarith
  exact le_trans hMt (mul_le_mul_of_nonneg_left hle hnonneg)

end Box

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {β D A B C : ℝ}

/-- **Bounded running maximum** (Tsitsiklis 1994, proof of Theorem 1, p. 192). On a probability
space with a filtration `ℱ` indexed by `ℕ`, under the hypotheses of `ae_bounded_of_growth`, almost
surely the running weighted maximum
`M(t) = max_{s ≤ t} ‖x(s)‖_v` (eq. (12)) is bounded above. -/
theorem ae_bddAbove_runMax
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range (runMax v fun s => x s ω)) := by
  obtain ⟨G₀, ε, hG₀, hε, hpar⟩ := exists_boxParams (β := β) (D := D) hβ hβ1
  have hscaled := ae_scaledIterate hx hτ_le hx0 hw_meas hα_adapted hτ_meas
    hF_meas hw hα01 hα_div hα_sq hv hβ hF hG₀ hε hpar
  filter_upwards [hscaled] with ω hω
  by_cases hB : BddAbove (Set.range (runMax v fun s => x s ω))
  · exact hB
  · obtain ⟨T, hT⟩ := hω
    obtain ⟨t₀, ht₀_ge, ht₀_le⟩ := exists_ge_le_boxRadius hG₀ hε hB T
    have hprem : runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω :=
      ht₀_le
    have hfreeze : ∀ n, boxRadius G₀ ε (runMax v fun s => x s ω) (t₀ + n) =
        boxRadius G₀ ε (runMax v fun s => x s ω) t₀ :=
      fun n => (hT t₀ ht₀_ge hprem n).1
    rw [bddAbove_def]
    refine ⟨(1 + ε) * boxRadius G₀ ε (runMax v fun s => x s ω) t₀, ?_⟩
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    exact le_one_add_mul_boxRadius_of_forall_eq hG₀ hε hfreeze t

/-- **Tsitsiklis (1994), Theorem 1.** On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with `x 0`, `α`, `τ` and `w` measurable as in
Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in the form `IsCenteredNoise` with the
envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`, Assumption 3 (divergent step sums, every
squared-step partial sum at most the deterministic `C`), Assumption 6 (positive weights `v`,
`0 ≤ β < 1` and `‖F y‖_v ≤ β ‖y‖_v + D`) and a Borel iteration map. Then almost surely the
iterates are bounded: some `K`, depending on the path, bounds every coordinate at every time.
The source's Assumption 1 is not used. -/
theorem ae_bounded_of_growth
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D) :
    ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K := by
  have hbdd := ae_bddAbove_runMax hx hτ_le hx0 hw_meas hα_adapted hτ_meas
    hF_meas hw hα01 hα_div hα_sq hv hβ hβ1 hF
  filter_upwards [hbdd] with ω hω
  obtain ⟨K₀, hK₀⟩ := hω
  have hrun0_le : runMax v (fun s => x s ω) 0 ≤ K₀ :=
    hK₀ (Set.mem_range_self 0)
  have h0_le_run0 : (0 : ℝ) ≤ runMax v (fun s => x s ω) 0 := by
    rw [runMax_zero]
    exact weightedMaxNorm_nonneg hv _
  have hK0_nonneg : (0 : ℝ) ≤ K₀ := le_trans h0_le_run0 hrun0_le
  refine ⟨(⨆ j, v j) * K₀, fun t i => ?_⟩
  have habs := abs_le_mul_weightedMaxNorm hv (x t ω) i
  have hw_le_run : weightedMaxNorm v (x t ω) ≤ runMax v (fun s => x s ω) t :=
    weightedMaxNorm_le_runMax v (fun s => x s ω) (le_refl t)
  have hrun_le : runMax v (fun s => x s ω) t ≤ K₀ :=
    hK₀ (Set.mem_range_self t)
  have hw_le_K0 : weightedMaxNorm v (x t ω) ≤ K₀ :=
    le_trans hw_le_run hrun_le
  have h1 : v i * weightedMaxNorm v (x t ω) ≤ v i * K₀ :=
    mul_le_mul_of_nonneg_left hw_le_K0 (le_of_lt (hv i))
  have h2 : v i * K₀ ≤ (⨆ j, v j) * K₀ :=
    mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range v) i)
      hK0_nonneg
  exact le_trans (le_trans habs h1) h2

end Main

section Counterexample

/-- The harmonic step `1 / (t + 1)` lies in `[0, 1]`. -/
private theorem sa_b_step_mem (t : ℕ) : 1 / ((t : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [div_le_one hpos]
  have hnn : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.zero_le t
  linarith

/-- The harmonic step sums diverge. -/
private theorem sa_b_harm_tendsto :
    Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n, 1 / ((t : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Telescoping bound for the squared harmonic partial sums. -/
private theorem sa_b_sq_aux (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt h1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt h2
    have hcast : ((((n + 1 : ℕ)) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hkey : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
      field_simp
      nlinarith [mul_nonneg h1.le hnn]
    linarith [ih, hkey]

/-- Every squared harmonic partial sum is at most `2`. -/
private theorem sa_b_sq_le (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤ 2 := by
  have h := sa_b_sq_aux n
  have hpos : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Translation by one in every coordinate is measurable. -/
private theorem sa_b_meas_add_one [Finite ι] :
    Measurable (fun y : ι → ℝ => fun i => y i + 1) := by
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i).add_const 1

/-- Translation by one satisfies the growth bound (9) with `β = 1`. -/
private theorem sa_b_growth_one [Finite ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    weightedMaxNorm v (fun i => y i + 1) ≤
      1 * weightedMaxNorm v y + weightedMaxNorm v (fun _ => 1) := by
  have h1 := weightedMaxNorm_nonneg hv y
  have h2 := weightedMaxNorm_nonneg hv (fun _ => (1 : ℝ))
  have hr : (0 : ℝ) ≤ 1 * weightedMaxNorm v y + weightedMaxNorm v (fun _ => 1) := by
    linarith
  refine weightedMaxNorm_le hv hr (fun i => ?_)
  have h3 := abs_le_mul_weightedMaxNorm hv y i
  have h4 := abs_le_mul_weightedMaxNorm hv (fun _ => (1 : ℝ)) i
  simp only [abs_one] at h4
  calc |(fun i => y i + 1) i| ≤ |y i| + 1 := by simpa using abs_add_le (y i) (1 : ℝ)
    _ ≤ v i * weightedMaxNorm v y + v i * weightedMaxNorm v (fun _ => 1) :=
        add_le_add h3 h4
    _ = v i * (1 * weightedMaxNorm v y + weightedMaxNorm v (fun _ => 1)) := by ring

/-- Zero noise is centered with zero envelope. -/
private theorem sa_b_centered_of_zero {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (t : ℕ) {w : Ω → ℝ} {B : Ω → ℝ}
    (hw : ∀ ω, w ω = 0) : IsCenteredNoise (ℱ t) μ w B := by
  constructor
  · have hInt : (fun ω : Ω => ENNReal.ofReal (w ω ^ 2)) = 0 := by
      funext ω
      simp only [hw ω]
      simp [ENNReal.ofReal_zero]
    rw [hInt, MeasureTheory.condLExp_zero]
    exact Filter.Eventually.of_forall fun _ => zero_le
  · have h1 : (fun ω : Ω => ENNReal.ofReal (w ω)) = 0 := by
      funext ω
      simp only [hw ω]
      simp [ENNReal.ofReal_zero]
    have h2 : (fun ω : Ω => ENNReal.ofReal (-w ω)) = 0 := by
      funext ω
      simp only [hw ω]
      simp [ENNReal.ofReal_zero]
    rw [h1, h2, MeasureTheory.condLExp_zero]

/-- **Assumption 6 cannot be dropped.** On every filtered probability space and for every finite
nonempty index type, there exist an iteration map, steps, noise, delays and iterates that satisfy
the update, Assumption 1 and every hypothesis of `ae_bounded_of_growth` other than Assumption 6
(with `A = B = 0` and `C = 2`), whose map meets the inequality of Assumption 6 with `β = 1` for
every positive weight vector but with no positive weights, `β < 1` and `D`, and whose iterates are
not almost surely bounded. The proof's witness is translation by one in every coordinate, zero
noise, no delays and the steps `1 / (t + 1)`, whose iterates are the harmonic partial sums; that
witness is not recorded in the statement, and the example is not in the source. -/
theorem exists_isAsyncIteration_not_ae_bounded {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) [Finite ι] [Nonempty ι] :
    ∃ (F : (ι → ℝ) → ι → ℝ) (α w : ι → ℕ → Ω → ℝ) (τ : ι → ι → ℕ → Ω → ℕ)
      (x : ℕ → Ω → ι → ℝ),
      IsAsyncIteration F α w τ x ∧ (∀ i j t ω, τ i j t ω ≤ t) ∧
      (∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop) ∧
      StronglyMeasurable[ℱ 0] (x 0) ∧ (∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t)) ∧
      (∀ i, StronglyAdapted ℱ (α i)) ∧ (∀ i j t, Measurable[ℱ t] (τ i j t)) ∧ Measurable F ∧
      (∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ 2) ∧
      (∀ v : ι → ℝ, (∀ i, 0 < v i) → ∀ y,
        weightedMaxNorm v (F y) ≤ 1 * weightedMaxNorm v y + weightedMaxNorm v (fun _ => 1)) ∧
      (¬∃ (v : ι → ℝ) (β D : ℝ), (∀ i, 0 < v i) ∧ β < 1 ∧
        ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D) ∧
      ¬∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K := by
  refine ⟨fun y i => y i + 1, fun i t ω => 1 / ((t : ℝ) + 1), fun i t ω => 0,
    fun i j t ω => t, fun t ω i => ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1),
    by
      intro t _ _
      change (∑ s ∈ Finset.range (t + 1), 1 / ((s : ℝ) + 1)) =
          (∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) + (1 / ((t : ℝ) + 1)) *
            (((∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) + 1) -
              (∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) + 0)
      have hS : ((∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) + 1) -
          (∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) + 0 = 1 := by ring
      simp only [Finset.sum_range_succ, hS, mul_one],
    by intro _ _ _ _; exact le_rfl,
    by exact Filter.Eventually.of_forall fun _ _ _ => tendsto_id,
    by
      simp only [Finset.sum_range_zero]
      exact stronglyMeasurable_const,
    by intro _ _; exact stronglyMeasurable_const,
    by intro _ _; exact stronglyMeasurable_const,
    by intro _ _ _; exact measurable_const,
    sa_b_meas_add_one,
    by intro _ t; exact sa_b_centered_of_zero μ ℱ t (fun _ => rfl),
    by exact Filter.Eventually.of_forall fun _ _ t => sa_b_step_mem t,
    by exact Filter.Eventually.of_forall fun _ _ => sa_b_harm_tendsto,
    by exact Filter.Eventually.of_forall fun _ _ n => sa_b_sq_le n,
    by intro v hv y; exact sa_b_growth_one v hv y,
    by
      rintro ⟨v, β, D, hv, hβ1, hF⟩
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      have hvi₀ : 0 < v i₀ := hv i₀
      have hne : v i₀ ≠ 0 := ne_of_gt hvi₀
      have key : ∀ n : ℕ, ((n : ℝ) + 1) / v i₀ ≤ β * ((n : ℝ) / v i₀) + D := by
        intro n
        classical
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
        set y : ι → ℝ := fun j => if j = i₀ then (n : ℝ) else 0 with hy
        have hFy := hF y
        have hFyi₀ : (fun y i => y i + 1) y i₀ = (n : ℝ) + 1 := by simp [hy]
        have hyi₀ : y i₀ = (n : ℝ) := by simp [hy]
        have hlb : ((n : ℝ) + 1) / v i₀ ≤ weightedMaxNorm v ((fun y i => y i + 1) y) := by
          have h := div_le_weightedMaxNorm v ((fun y i => y i + 1) y) i₀
          rw [hFyi₀, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at h
          exact h
        have hub : weightedMaxNorm v y ≤ (n : ℝ) / v i₀ := by
          refine weightedMaxNorm_le hv (div_nonneg hnn hvi₀.le) (fun j => ?_)
          by_cases hj : j = i₀
          · rw [hj]
            rw [hyi₀, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
            rw [mul_comm (v i₀), div_mul_cancel₀ _ hne]
          · have hyj : y j = 0 := by simp [hy, hj]
            have hpos : (0 : ℝ) ≤ v j * ((n : ℝ) / v i₀) :=
              mul_nonneg (le_of_lt (hv j)) (div_nonneg hnn hvi₀.le)
            simp only [hyj, abs_zero]
            exact hpos
        have hlb2 : (n : ℝ) / v i₀ ≤ weightedMaxNorm v y := by
          have h := div_le_weightedMaxNorm v y i₀
          rw [hyi₀, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))] at h
          exact h
        have hWy : weightedMaxNorm v y = (n : ℝ) / v i₀ := le_antisymm hub hlb2
        rw [hWy] at hFy
        exact le_trans hlb hFy
      have hβ' : (0 : ℝ) < 1 - β := by linarith
      have hle : ∀ n : ℕ, (n : ℝ) * (1 - β) ≤ D * v i₀ - 1 := by
        intro n
        have h := key n
        have h2 := mul_le_mul_of_nonneg_right h hvi₀.le
        rw [div_mul_cancel₀ _ hne] at h2
        have e2 : (β * ((n : ℝ) / v i₀) + D) * v i₀ = β * (n : ℝ) + D * v i₀ := by
          have hmul : β * ((n : ℝ) / v i₀) * v i₀ = β * (n : ℝ) := by
            rw [mul_assoc, div_mul_cancel₀ _ hne]
          rw [add_mul, hmul]
        rw [e2] at h2
        linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((D * v i₀ - 1) / (1 - β))
      have h4 := hle N
      have h5 : D * v i₀ - 1 < (N : ℝ) * (1 - β) := (div_lt_iff₀ hβ').mp hN
      linarith,
    by
      intro hcon
      obtain ⟨_, K, hK⟩ := hcon.exists
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      have hH : Tendsto (fun t : ℕ => ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)) atTop atTop :=
        sa_b_harm_tendsto
      obtain ⟨t, ht⟩ := (hH.eventually (Filter.eventually_gt_atTop K)).exists
      have ht' : K < ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1) := ht
      have hKt : |∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1)| ≤ K := hK t i₀
      have hnn : (0 : ℝ) ≤ ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1) :=
        Finset.sum_nonneg fun s _ => by positivity
      rw [abs_of_nonneg hnn] at hKt
      linarith⟩

end Counterexample

end Cslib.MachineLearning.StochasticApproximation.Boundedness
