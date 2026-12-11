/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small integrals with unbounded spikes at every point

At height $n+1$ use a closed grid of mesh $(n+1)^{-2}$. Encoding the level and cell in a
single index gives a sequence. Cells outside the grid contribute zero, and every point,
including the right endpoint, is hit at every height.
-/

public section

open MeasureTheory Set Filter
open scoped unitInterval Topology

namespace MeasureTheory

private def gridDen (n : ℕ) := (n + 1) ^ 2

private noncomputable def cell (n j : ℕ) : Set I :=
  (Subtype.val : I → ℝ) ⁻¹' Icc ((j : ℝ) / gridDen n) ((j + 1 : ℝ) / gridDen n)

private lemma cell_meas (n j : ℕ) : MeasurableSet (cell n j) :=
  measurableSet_Icc.preimage measurable_subtype_coe

private lemma cell_mass_le (n j : ℕ) : volume.real (cell n j) ≤ 1 / (gridDen n : ℝ) := by
  have hp : 0 < (gridDen n : ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.succ_pos n) 2)
  have hs : Subtype.val '' cell n j ⊆ Icc ((j : ℝ) / gridDen n) ((j + 1 : ℝ) / gridDen n) :=
    image_preimage_subset _ _
  rw [measureReal_def, unitInterval.volume_apply]
  apply le_trans (ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono hs))
  rw [Real.volume_Icc, ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

private lemma cell_cover (n : ℕ) (x : I) : ∃ j ≤ gridDen n, x ∈ cell n j := by
  let D := gridDen n
  have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.succ_pos n) 2)
  refine ⟨⌊(x : ℝ) * D⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_right x.property.2 hp.le
  · constructor
    · exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg x.property.1 hp.le))
    · exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le

private noncomputable def spike (k : ℕ) (x : I) : ℝ :=
  let n := k.unpair.1
  let j := k.unpair.2
  if j ≤ gridDen n then (cell n j).indicator (fun _ ↦ (n : ℝ) + 1) x else 0

private lemma spike_active (k : ℕ) (h : k.unpair.2 ≤ gridDen k.unpair.1) :
    spike k = (cell k.unpair.1 k.unpair.2).indicator (fun _ ↦ (k.unpair.1 : ℝ) + 1) := by
  funext x; simp [spike, h]

private lemma spike_inactive (k : ℕ) (h : ¬k.unpair.2 ≤ gridDen k.unpair.1) : spike k = 0 := by
  funext x; simp [spike, h]

private lemma spike_meas (k : ℕ) : Measurable (spike k) := by
  by_cases h : k.unpair.2 ≤ gridDen k.unpair.1
  · rw [spike_active k h]
    exact measurable_const.indicator (cell_meas _ _)
  · rw [spike_inactive k h]; exact measurable_const

private lemma spike_integrable (k : ℕ) : Integrable (spike k) := by
  by_cases h : k.unpair.2 ≤ gridDen k.unpair.1
  · rw [spike_active k h]
    exact (integrable_const _).indicator (cell_meas _ _)
  · rw [spike_inactive k h]; exact integrable_zero _ _ _

private lemma spike_nonneg (k : ℕ) (x : I) : 0 ≤ spike k x := by
  simp only [spike]; split_ifs
  · exact indicator_nonneg (fun _ _ ↦ by positivity) _
  · exact le_rfl

private lemma spike_integral_small (k : ℕ) (h : k.unpair.2 ≤ gridDen k.unpair.1) :
    (∫ x, spike k x) ≤ 1 / ((k.unpair.1 : ℝ) + 1) := by
  set n := k.unpair.1
  set j := k.unpair.2
  have hs : spike k = (cell n j).indicator (fun _ ↦ (n : ℝ) + 1) := by
    funext x; simp [spike, n, j, h]
  rw [hs, integral_indicator_const _ (cell_meas n j), smul_eq_mul]
  calc
    _ ≤ (1 / (gridDen n : ℝ)) * (n + 1) := mul_le_mul_of_nonneg_right (cell_mass_le n j)
      (by positivity)
    _ = _ := by simp only [gridDen, Nat.cast_pow, Nat.cast_add, Nat.cast_one]; field_simp

private lemma spike_integrals_vanish : Tendsto (fun k ↦ ∫ x, spike k x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
  refine ⟨(gridDen N + 1) ^ 2, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (spike_nonneg k))]
  by_cases h : k.unpair.2 ≤ gridDen k.unpair.1
  · have hn : N ≤ k.unpair.1 := by
      by_contra! hh
      have hgrid : gridDen k.unpair.1 ≤ gridDen N := by unfold gridDen; gcongr
      have hsmall : max k.unpair.1 k.unpair.2 ≤ gridDen N := max_le (by
        have := Nat.le_self_pow (by decide : 2 ≠ 0) (N + 1); dsimp [gridDen]; omega) (h.trans hgrid)
      have hpair := Nat.pair_lt_max_add_one_sq k.unpair.1 k.unpair.2
      rw [Nat.pair_unpair] at hpair
      exact (not_lt_of_ge hk) (hpair.trans_le (by gcongr))
    apply (spike_integral_small k h).trans_lt
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ 1 / ((k.unpair.1 : ℝ) + 1))] using hN _ hn
  · simpa [spike, h] using hε

private lemma spike_unbounded (m : ℕ) (x : I) (B : ℝ) : ∃ k ≥ m, B < spike k x := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  let l := max n m
  obtain ⟨j, hj, hx⟩ := cell_cover l x
  refine ⟨Nat.pair l j, (le_max_right n m).trans (Nat.left_le_pair _ _), ?_⟩
  simp only [spike, Nat.unpair_pair, hj, ite_true, indicator_of_mem hx]
  have hnl : (n : ℝ) ≤ l := by exact_mod_cast (le_max_left n m)
  linarith

/-- **A finite family of small-integral functions hits every point at a prescribed height.**
For each integer $n\ge0$ there are $(n+1)^2+1$ nonnegative integrable Borel functions on the
closed unit interval with Lebesgue measure. Each has integral at most $1/(n+1)$, and at each
point at least one of these functions takes the value $n+1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 13,
p. 100, https://measure.axler.net/; the finite grid construction is derived here to supply
the sequence in the exercise. -/
theorem exists_finite_spikes_cover_unitInterval (n : ℕ) :
    ∃ g : Fin ((n + 1) ^ 2 + 1) → I → ℝ, (∀ j, Measurable (g j) ∧ Integrable (g j) ∧
      (∀ x, 0 ≤ g j x) ∧ (∫ x, g j x) ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ x, ∃ j, g j x = (n : ℝ) + 1 := by
  refine ⟨fun j ↦ spike (Nat.pair n j.val), fun j ↦ ⟨spike_meas _, spike_integrable _,
    spike_nonneg _, ?_⟩, fun x ↦ ?_⟩
  · have hj : j.val ≤ gridDen n := Nat.lt_succ_iff.mp j.isLt
    simpa only [Nat.unpair_pair] using spike_integral_small (Nat.pair n j.val)
      (by simpa only [Nat.unpair_pair] using hj)
  · obtain ⟨j, hj, hx⟩ := cell_cover n x
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, by simp [spike, Nat.unpair_pair, hj, hx]⟩

/-- **Vanishing integrals with unbounded tails at every point of the unit interval.**
There is a sequence of nonnegative integrable real-valued Borel functions $f_k$ on the closed
unit interval such that $\int f_k\,d\lambda\to0$ for Lebesgue measure $\lambda$, but for every
$x$ in that interval, every starting index $m$, and every real $B$, some $k\ge m$ satisfies
$f_k(x)>B$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 13,
p. 100, https://measure.axler.net/; the construction also makes each term integrable. -/
theorem exists_small_integrals_unbounded_tails_unitInterval :
    ∃ f : ℕ → I → ℝ, (∀ k, Measurable (f k)) ∧ (∀ k, Integrable (f k)) ∧ (∀ k x, 0 ≤ f k x) ∧
      Tendsto (fun k ↦ ∫ x, f k x) atTop (𝓝 0) ∧ ∀ m x B, ∃ k ≥ m, B < f k x :=
  ⟨spike, spike_meas, spike_integrable, spike_nonneg, spike_integrals_vanish, spike_unbounded⟩

/-- **Summable absolute integrals give convergence to zero on a measurable set of full measure.**
Let $f_n:X\to\mathbb R$ on a measure space $(X,\mathcal S,\mu)$. Suppose each $|f_n|$ agrees
almost everywhere with a measurable function and $\sum_n\int |f_n|\,d\mu<\infty$, using the
nonnegative integral. Then some $E\in\mathcal S$ has $\mu(X\setminus E)=0$ and $f_n(x)\to0$
for every $x\in E$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 11,
p. 85, https://measure.axler.net/; the version for almost-everywhere measurable absolute values
is derived here using countable additivity of the nonnegative integral. -/
theorem exists_conull_tendsto_zero_of_summable_integrals {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : ℕ → X → ℝ) (hm : ∀ n, AEMeasurable (fun x ↦ ‖f n x‖ₑ) μ)
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ ∂μ) ≠ ⊤) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  have hfinite := ae_lt_top' (AEMeasurable.tsum hm) (by rwa [lintegral_tsum hm])
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    filter_upwards [hfinite] with x hx
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne).of_norm.tendsto_atTop_zero
  obtain ⟨N, hN, hmN, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
  exact ⟨Nᶜ, hmN.compl, by simpa using hμN, fun x hx ↦ by_contra fun h ↦ hx (hN h)⟩

/-- **Pointwise decay of measurable functions with summable absolute integrals.**
Let $(X,\mathcal S,\mu)$ be a measure space and let each $f_n:X\to\mathbb R$ be measurable.
If $\sum_n\int_X |f_n|\,d\mu$ is finite, there is a measurable set $E$ with
$\mu(X\setminus E)=0$ such that $f_n(x)\to0$ at every $x\in E$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 11,
p. 85, https://measure.axler.net/. -/
theorem exists_conull_tendsto_zero_of_measurable_of_summable_integrals {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (f : ℕ → X → ℝ) (hm : ∀ n, Measurable (f n))
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ ∂μ) ≠ ⊤) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) :=
  exists_conull_tendsto_zero_of_summable_integrals f (fun n ↦ (hm n).eNorm.aemeasurable) hs

end MeasureTheory
