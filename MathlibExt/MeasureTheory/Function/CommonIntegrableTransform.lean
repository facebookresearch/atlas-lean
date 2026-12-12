/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A common increasing transform making a countable family integrable

Sum capped linear functions with positive slopes. The slopes are chosen small enough that the
integral of the next term is small for the first finitely many functions at once. Each term
still reaches one, so their sum is unbounded.
-/

public section

open Set Filter MeasureTheory Finset
open scoped Topology NNReal ENNReal

namespace MeasureTheory

private noncomputable def cap (n : ℕ) (t : ℝ≥0) : ℝ := min ((1 / 2 : ℝ) ^ n * t) 1

private lemma cap_nonneg (n : ℕ) (t : ℝ≥0) : 0 ≤ cap n t :=
  le_min (mul_nonneg (by positivity) t.coe_nonneg) zero_le_one

private lemma cap_mono (n : ℕ) : Monotone (cap n) := fun _ _ h ↦
  min_le_min_right _ (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (by positivity))

private lemma cap_cont (n : ℕ) : Continuous (cap n) := by unfold cap; fun_prop

private lemma cap_decay (t : ℝ≥0) : Tendsto (fun n ↦ cap n t) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const (t : ℝ)
  simpa only [cap, zero_mul, min_eq_left zero_le_one] using
    ht.min (tendsto_const_nhds (x := (1 : ℝ)))

private lemma choose_cap_indices {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℕ → X → ℝ≥0} (hf : ∀ i, AEMeasurable (f i) μ) :
    ∃ m : ℕ → ℕ, (∀ n, n ≤ m n) ∧
      ∀ n i, i ≤ n → (∫ x, cap (m n) (f i x) ∂μ) ≤ (1 / 2 : ℝ) ^ n := by
  have hlim (i : ℕ) : Tendsto (fun k ↦ ∫ x, cap k (f i x) ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun k x ↦ cap k (f i x)) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((cap_cont k).measurable.comp_aemeasurable (hf i)).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (cap_nonneg _ _)]; exact min_le_right _ _)
      (.of_forall fun x ↦ cap_decay (f i x))
  have h (n : ℕ) : ∃ k ≥ n, ∀ i ≤ n, (∫ x, cap k (f i x) ∂μ) ≤ (1 / 2 : ℝ) ^ n := by
    have ev := (Finset.eventually_all (range (n + 1))).mpr (fun i _ ↦
      (hlim i).eventually_lt_const (show 0 < (1 / 2 : ℝ) ^ n by positivity))
    obtain ⟨k, hk, hall⟩ := ((eventually_ge_atTop n).and ev).exists
    exact ⟨k, hk, fun i hi ↦ (hall i (mem_range.mpr (by omega))).le⟩
  choose m hmn hm using h
  exact ⟨m, hmn, hm⟩

/-- **One continuous increasing transform makes a countable family integrable.**
On a finite measure space let $f_i$ be a sequence of almost everywhere measurable functions
with finite nonnegative values. There exists a continuous strictly increasing map $g$ of the
nonnegative half-line to itself, with $g(0)=0$ and $g(t)\to\infty$ as $t\to\infty$, such that
every $g\circ f_i$ is integrable. No bound on the integrals uniform in $i$ is asserted.

Source: derived here. The single-function question is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §6.2, Exercise 6.9, p. 56,
https://bass.math.uconn.edu/. The hint on pp. 425–426 uses tail thresholds and linear
interpolation; the simultaneous construction by a sum of capped linear functions is proved here. -/
theorem exists_common_integrable_increasing_transform {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ≥0} (hf : ∀ i, AEMeasurable (f i) μ) :
    ∃ g : ℝ≥0 → ℝ≥0, Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧ Tendsto g atTop atTop ∧
      ∀ i, Integrable (fun x ↦ (g (f i x) : ℝ)) μ := by
  obtain ⟨m, hm, hi⟩ := choose_cap_indices hf
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ m n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm n)
  have hub (n : ℕ) (t : ℝ≥0) : cap (m n) t ≤ (1 / 2 : ℝ) ^ n * t :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (hpow n) t.coe_nonneg)
  have hsum (t : ℝ≥0) : Summable (fun n ↦ cap (m n) t) :=
    (summable_geometric_two.mul_right (t : ℝ)).of_nonneg_of_le (fun _ ↦ cap_nonneg _ _) (hub · t)
  let g (t : ℝ≥0) : ℝ≥0 := ⟨∑' n, cap (m n) t, tsum_nonneg fun _ ↦ cap_nonneg _ _⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    apply ContinuousOn.continuousAt (s := Iio (t + 1)) _ (Iio_mem_nhds (lt_add_one t))
    apply continuousOn_tsum (fun n ↦ (cap_cont (m n)).continuousOn)
      (summable_geometric_two.mul_right ((t : ℝ) + 1))
    intro n u hu
    rw [Real.norm_of_nonneg (cap_nonneg _ _)]
    exact (hub n u).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu.le) (by positivity))
  have hstrict : StrictMono g := by
    intro t u htu
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (u : ℝ)
    obtain ⟨k, hk⟩ := (ht.eventually_lt_const (by simp : 0 * (u : ℝ) < 1)).exists
    have hku : (1 / 2 : ℝ) ^ m k * u < 1 :=
      (mul_le_mul_of_nonneg_right (hpow k) u.coe_nonneg).trans_lt hk
    have hktu := mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr htu)
      (show 0 < (1 / 2 : ℝ) ^ m k by positivity)
    apply NNReal.coe_lt_coe.mp
    apply (hsum t).tsum_lt_tsum (fun n ↦ cap_mono (m n) htu.le) (i := k) _ (hsum u)
    simpa only [cap, min_eq_left hku.le, min_eq_left (hktu.trans hku).le] using hktu
  refine ⟨g, hg, hstrict, by apply Subtype.ext; simp [g, cap], ?_, ?_⟩
  · apply hstrict.monotone.tendsto_atTop_atTop
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (b : ℝ)
    let c (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ m n
    let T := ∑ n ∈ range N, (c n)⁻¹
    have he (n : ℕ) (hn : n ∈ range N) : cap (m n) T = 1 := by
      have hc : 0 < c n := by dsimp [c]; positivity
      have hle : (c n)⁻¹ ≤ T :=
        single_le_sum (f := fun i ↦ (c i)⁻¹) (fun _ _ ↦ bot_le) hn
      have hmul : 1 ≤ c n * T := by
        simpa [hc.ne'] using mul_le_mul_of_nonneg_left hle hc.le
      exact min_eq_right (by exact_mod_cast hmul)
    refine ⟨T, NNReal.coe_le_coe.mp (hN.trans ?_)⟩
    calc (N : ℝ) = ∑ _ ∈ range N, (1 : ℝ) := by simp
         _ = ∑ n ∈ range N, cap (m n) T := sum_congr rfl fun n hn ↦ (he n hn).symm
         _ ≤ _ := (hsum T).sum_le_tsum _ (fun n _ ↦ cap_nonneg _ _)
  · intro i
    let F (n : ℕ) (x : X) := cap (m n) (f i x)
    have hfF (n : ℕ) : AEMeasurable (F n) μ := (cap_cont _).measurable.comp_aemeasurable (hf i)
    have hFi (n : ℕ) : Integrable (F n) μ :=
      (integrable_const (1 : ℝ)).mono' (hfF n).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (cap_nonneg _ _ : 0 ≤ F n x)]; exact min_le_right _ _)
    have hI : Summable (fun n ↦ ∫ x, F n x ∂μ) :=
      summable_geometric_two.of_norm_bounded_eventually_nat (by
        filter_upwards [eventually_ge_atTop i] with n hn
        rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ cap_nonneg _ _ : 0 ≤ ∫ x, F n x ∂μ)]
        exact hi n i hn)
    let S (x : X) := ∑' n, F n x
    have hpos (x : X) : 0 ≤ S x := tsum_nonneg (fun n ↦ cap_nonneg _ _)
    have hmeas := (NNReal.continuous_coe.comp hg).measurable.comp_aemeasurable (hf i)
    refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hpos)).mpr ?_⟩
    have he (x : X) : ENNReal.ofReal (S x) = ∑' n, ENNReal.ofReal (F n x) :=
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ cap_nonneg _ _) (hsum (f i x))
    simp_rw [he]
    rw [lintegral_tsum (fun n ↦ (hfF n).ennreal_ofReal)]
    have hterm (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hFi n)
      (Eventually.of_forall fun x ↦ cap_nonneg _ _ : 0 ≤ᵐ[μ] F n)
    simp_rw [← hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun x ↦ cap_nonneg _ _) hI]
    exact ENNReal.ofReal_lt_top

/-- **Finite measure is equivalent to integrability after a suitable increasing transform.**
A measure space has finite total mass if and only if for every measurable finite nonnegative
function $f$ there is a continuous, strictly increasing, unbounded self-map $g$ of the
nonnegative half-line such that $g\circ f$ is integrable. The choice of $g$ may depend on $f$.

Source: the forward direction is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §6.2, Exercise 6.9, p. 56, https://bass.math.uconn.edu/.
The hint on pp. 425–426 interpolates between increasing thresholds with small tail masses.
The converse is derived here by testing the constant one. -/
theorem isFiniteMeasure_iff_integrable_increasing_transform {X : Type*} [MeasurableSpace X]
    (μ : Measure X) : IsFiniteMeasure μ ↔ ∀ f : X → ℝ≥0, Measurable f →
      ∃ g : ℝ≥0 → ℝ≥0, Continuous g ∧ StrictMono g ∧ Tendsto g atTop atTop ∧
        Integrable (fun x ↦ (g (f x) : ℝ)) μ := by
  constructor
  · intro hμ f hf
    obtain ⟨g, hc, hs, _, ht, hi⟩ := exists_common_integrable_increasing_transform (μ := μ)
      (f := fun _ ↦ f) (fun _ ↦ hf.aemeasurable)
    exact ⟨g, hc, hs, ht, hi 0⟩
  · intro h
    obtain ⟨g, _, hs, _, hi⟩ := h (fun _ ↦ 1) measurable_const
    have hpos : 0 < g 1 := (zero_le (a := g 0)).trans_lt (hs zero_lt_one)
    exact (integrable_const_iff_isFiniteMeasure (NNReal.coe_pos.mpr hpos).ne').mp hi

end MeasureTheory
