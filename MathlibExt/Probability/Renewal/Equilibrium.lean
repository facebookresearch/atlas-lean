/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Queueing.EquilibriumResidualMeasure

import Mathlib.Probability.StrongLaw

/-!
# The equilibrium renewal process

Let `μ` be a law on `[0, ∞)` with finite positive mean `m`, the law of the interarrival times of a
renewal process. In the *equilibrium renewal process* (Gallager 2011, §4.8.3) the first arrival
time `T 0` has the equilibrium residual law of `μ`, with density `μ (t, ∞) / m` on `[0, ∞)`
(`ProbabilityTheory.equilibriumResidualMeasure μ`), the later interarrival times `T 1, T 2, …`
have the law `μ`, and all of them are independent. Gallager introduces it as the delayed renewal
process that an ordinary renewal process looks like when it is observed from a time far after its
start: when `μ` is not arithmetic, the residual life at time `t`, the time from `t` to the next
renewal, converges in law to the equilibrium residual law as `t → ∞` (Gallager 2011, §4.8.3).
Its renewal function is `t / m` (Gallager 2011, §4.8.3): the expected number of arrivals in
`[0, t]` is exactly `t / m` at every time `t ≥ 0`, and not only asymptotically as in the
elementary renewal theorem (`lintegral_count_of_hasLaw_equilibriumResidualMeasure`).

Keeping each point of a counting process with probability `p`, independently of the number of
points, keeps the fraction `p` of its expected number of points
(`PoissonProcess.lintegral_thinning`).

## Main results

* `ProbabilityTheory.lintegral_count_of_hasLaw_equilibriumResidualMeasure`: for the equilibrium
  renewal process, `E[N t] = t / m`, where `N = PoissonProcess.count T` counts the arrivals in
  `[0, t]`.
* `ProbabilityTheory.PoissonProcess.lintegral_thinning`: the expected number of points of the
  thinning `PoissonProcess.thinning N B t` is `p E[N t]`.

## Implementation notes

The arrivals are `S (n + 1) = T 0 + R n`, where `R n = T 1 + ⋯ + T n`. Conditioning on `R n`,
whose law `ν` is concentrated on `[0, ∞)`, and using the density of `T 0`, both
`m P(S (n + 1) ≤ t)` and `∫_0^t P(R n ≤ y < R (n + 1)) dy` equal
`∫ (∫_0^{t - x} μ (a, ∞) da) dν(x)`. Summing over `n`, the events `R n ≤ y < R (n + 1)` partition
the sample space for `y ≥ 0`, since `R n → ∞` almost surely by the strong law of large numbers;
hence `m E[N t] = t`. Expectations are lower Lebesgue integrals in `ℝ≥0∞`, and the mean is
`m = ∫⁻ x, ENNReal.ofReal x ∂μ`, as for `equilibriumResidualMeasure`.

## References

* R. G. Gallager, *Discrete Stochastic Processes*, course notes for MIT 6.262, MIT
  OpenCourseWare (2011), ch. 4, §4.8 (delayed renewal processes), §4.8.3 (the equilibrium
  process).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- The strict tail of a measure on `ℝ` is measurable, being antitone.
private lemma measurable_measure_Ioi (μ : Measure ℝ) : Measurable fun t : ℝ ↦ μ (Ioi t) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)

-- Translating a window: `∫_x^t f (y - x) dy = ∫_0^{t - x} f a da`.
private lemma setLIntegral_Icc_comp_sub (f : ℝ → ℝ≥0∞) (x t : ℝ) :
    ∫⁻ y in Icc x t, f (y - x) = ∫⁻ a in Icc 0 (t - x), f a := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  conv_rhs => rw [← lintegral_sub_right_eq_self _ x]
  congr 1
  ext y
  by_cases hy : y ∈ Icc x t
  · have hy' : y - x ∈ Icc 0 (t - x) := ⟨sub_nonneg.2 hy.1, sub_le_sub_right hy.2 x⟩
    rw [indicator_of_mem hy, indicator_of_mem hy']
  · have hy' : y - x ∉ Icc 0 (t - x) := fun h ↦
      hy ⟨sub_nonneg.1 h.1, by linarith [h.2]⟩
    rw [indicator_of_notMem hy, indicator_of_notMem hy']

-- The key identity, for one arrival: with `D` of the equilibrium residual law of `μ`, `X ≥ 0`
-- independent of `D`, and `Y` of law `μ` independent of `X`,
-- `m P(D + X ≤ t) = ∫_0^t P(X ≤ y < X + Y) dy`.
private lemma mean_mul_measure_add_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hm₀ : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hm₁ : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) {D X Y : Ω → ℝ}
    (hD : HasLaw D (equilibriumResidualMeasure μ) P) (hY : HasLaw Y μ P)
    (hX : AEMeasurable X P) (hX₀ : ∀ᵐ ω ∂P, 0 ≤ X ω) (hDX : IndepFun D X P)
    (hXY : IndepFun X Y P) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal x ∂μ) * P {ω | D ω + X ω ≤ t} =
      ∫⁻ y in Icc 0 t, P {ω | X ω ≤ y ∧ y < X ω + Y ω} := by
  set m := ∫⁻ x, ENNReal.ofReal x ∂μ with hm
  set ν := P.map X with hν
  have hXν : HasLaw X ν P := hasLaw_map hX
  have : IsProbabilityMeasure (equilibriumResidualMeasure μ) := hD.map_eq ▸ inferInstance
  have hν₀ : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [hν, ae_map_iff hX measurableSet_Ici]
    exact hX₀
  set g : ℝ → ℝ≥0∞ := fun a ↦ μ (Ioi a) with hg
  have hgm : Measurable g := measurable_measure_Ioi μ
  -- The common value `∫ (∫_0^{t - x} g) dν(x)`.
  set I : ℝ≥0∞ := ∫⁻ x, (∫⁻ a in Icc 0 (t - x), g a) ∂ν with hI
  -- The left side.
  have hL : m * P {ω | D ω + X ω ≤ t} = I := by
    have hprod := hDX.hasLaw_prod hD hXν
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [show {ω | D ω + X ω ≤ t} = {ω | (D ω, X ω).1 + (D ω, X ω).2 ≤ t} from rfl,
      hprod.measure_eq hmeas, Measure.prod_apply_symm hmeas]
    have hsec (x : ℝ) : equilibriumResidualMeasure μ
        ((fun d ↦ (d, x)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ t}) =
        (∫⁻ a in Icc 0 (t - x), g a) / m := by
      have hset : (fun d ↦ (d, x)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ t} = Iic (t - x) := by
        ext d
        simp [le_sub_iff_add_le]
      rw [hset, equilibriumResidualMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ hgm]
    simp_rw [hsec, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hm₀.ne'), ← mul_assoc,
      mul_comm m, mul_assoc, ENNReal.mul_inv_cancel hm₀.ne' hm₁.ne, mul_one]
  -- The right side.
  have hR : ∫⁻ y in Icc 0 t, P {ω | X ω ≤ y ∧ y < X ω + Y ω} = I := by
    have hprod := hXY.hasLaw_prod hXν hY
    set F : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ g (p.2 - p.1) with hF
    have hFm : Measurable F :=
      (hgm.comp (measurable_snd.sub measurable_fst)).indicator
        (measurableSet_le measurable_fst measurable_snd)
    have hpt (y : ℝ) : P {ω | X ω ≤ y ∧ y < X ω + Y ω} = ∫⁻ x, F (x, y) ∂ν := by
      have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ y ∧ y < p.1 + p.2} :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
      rw [show {ω | X ω ≤ y ∧ y < X ω + Y ω} =
          {ω | (X ω, Y ω).1 ≤ y ∧ y < (X ω, Y ω).1 + (X ω, Y ω).2} from rfl,
        hprod.measure_eq hmeas, Measure.prod_apply hmeas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxy : x ≤ y
      · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ y ∧ y < p.1 + p.2} = Ioi (y - x) := by
          ext u
          simp [hxy, sub_lt_iff_lt_add']
        rw [hset, hF, indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from hxy)]
      · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ y ∧ y < p.1 + p.2} = ∅ := by
          ext u
          simp [hxy]
        rw [hset, measure_empty, hF,
          indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from hxy)]
    simp_rw [hpt]
    have hFm' : AEMeasurable (Function.uncurry fun y x ↦ F (x, y))
        ((volume.restrict (Icc 0 t)).prod ν) := (hFm.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hFm', hI]
    refine lintegral_congr_ae ?_
    filter_upwards [hν₀] with x hx
    rw [← setLIntegral_Icc_comp_sub g x t, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_indicator measurableSet_Icc]
    congr 1
    ext y
    by_cases hy0 : y ∈ Icc 0 t
    · by_cases hxy : x ≤ y
      · rw [indicator_of_mem hy0, indicator_of_mem (show y ∈ Icc x t from ⟨hxy, hy0.2⟩), hF,
          indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from hxy)]
      · rw [indicator_of_mem hy0, indicator_of_notMem (show y ∉ Icc x t from fun h ↦ hxy h.1), hF,
          indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from hxy)]
    · rw [indicator_of_notMem hy0,
        indicator_of_notMem (show y ∉ Icc x t from fun h ↦ hy0 ⟨hx.trans h.1, h.2⟩)]
  rw [hL, hR]

-- A law on `[0, ∞)` with finite mean has an integrable identity.
private lemma integrable_id_of_lintegral_lt_top {μ : Measure ℝ} (hμ : μ (Iio 0) = 0)
    (hm₁ : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) : Integrable id μ := by
  have hμ₀ : 0 ≤ᵐ[μ] id := by
    rw [EventuallyLE, ae_iff]
    simp only [Pi.zero_apply, id_eq, not_le]
    exact hμ
  exact ⟨aestronglyMeasurable_id, (hasFiniteIntegral_iff_ofReal hμ₀).2 hm₁⟩

-- The sums `T 1 + ⋯ + T n` of i.i.d. interarrival times of finite positive mean tend to infinity
-- almost surely, by the strong law of large numbers.
private lemma ae_tendsto_sum_atTop {μ : Measure ℝ} (hμ : μ (Iio 0) = 0)
    (hm₀ : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hm₁ : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞)
    {T : ℕ → Ω → ℝ} (hT : ∀ n, HasLaw (T (n + 1)) μ P) (hind : iIndepFun T P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T (i + 1) ω) atTop atTop := by
  have hint : Integrable id μ := integrable_id_of_lintegral_lt_top hμ hm₁
  have hlaw := strong_law_ae_real (fun i ↦ T (i + 1)) ((hT 0).integrable hint)
    (fun i j hij ↦ (hind.precomp Nat.succ_injective).indepFun hij)
    (fun i ↦ ⟨(hT i).aemeasurable, (hT 0).aemeasurable, (hT i).map_eq.trans (hT 0).map_eq.symm⟩)
  have hmean : 0 < ∫ ω, T (0 + 1) ω ∂P := by
    have hμ₀ : 0 ≤ᵐ[μ] fun x : ℝ ↦ x := by
      rw [EventuallyLE, ae_iff]
      simp only [Pi.zero_apply, not_le]
      exact hμ
    rw [(hT 0).integral_eq, integral_eq_lintegral_of_nonneg_ae hμ₀ aestronglyMeasurable_id]
    exact ENNReal.toReal_pos hm₀.ne' hm₁.ne
  filter_upwards [hlaw] with ω hω
  refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hmean hω).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  field_simp

-- Almost surely exactly one `n` has `R n ≤ y < R (n + 1)`, for nondecreasing `R` with
-- `R 0 = 0 ≤ y` that tend to infinity; so the probabilities of these events sum to `1`.
private lemma tsum_measure_window [IsProbabilityMeasure P] {R : ℕ → Ω → ℝ}
    (hRm : ∀ n, AEMeasurable (R n) P) (hR₀ : ∀ ω, R 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ R n ω)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ R n ω) atTop atTop) {y : ℝ} (hy : 0 ≤ y) :
    ∑' n, P {ω | R n ω ≤ y ∧ y < R (n + 1) ω} = 1 := by
  have hnull (n : ℕ) : NullMeasurableSet {ω | R n ω ≤ y ∧ y < R (n + 1) ω} P :=
    (nullMeasurableSet_le (hRm n) aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const (hRm (n + 1)))
  have hae (n : ℕ) : AEMeasurable
      ({ω | R n ω ≤ y ∧ y < R (n + 1) ω}.indicator (1 : Ω → ℝ≥0∞)) P :=
    aemeasurable_one.indicator₀ (hnull n)
  simp_rw [← lintegral_indicator_one₀ (hnull _)]
  rw [← lintegral_tsum hae]
  have hsum : ∀ᵐ ω ∂P, ∑' n, {ω | R n ω ≤ y ∧ y < R (n + 1) ω}.indicator 1 ω = (1 : ℝ≥0∞) := by
    filter_upwards [hmono, htend] with ω hm ht
    have hex : ∃ n, y < R n ω := (ht.eventually_gt_atTop y).exists
    set N := Nat.find hex with hN
    have hN₀ : N ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [← hN, h0, hR₀] at this
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN₀
    have hk₁ : y < R (k + 1) ω := by
      have := Nat.find_spec hex
      rwa [← hN, hk] at this
    have hk₀ : R k ω ≤ y := by
      have := Nat.find_min hex (show k < N by omega)
      exact not_lt.1 this
    rw [tsum_eq_single k]
    · simp [indicator, hk₀, hk₁]
    · intro n hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : R (n + 1) ω ≤ y := not_lt.1 (Nat.find_min hex (show n + 1 < N by omega))
        simp [indicator, not_lt.2 this]
      · have : y < R n ω := lt_of_lt_of_le hk₁ (hm (show k + 1 ≤ n by omega))
        simp [indicator, not_le.2 this]
  rw [lintegral_congr_ae hsum, lintegral_one, measure_univ]

/-- **Renewal function of the equilibrium renewal process** (Gallager 2011, §4.8.3). Let `μ` be a
law on `[0, ∞)` (`μ (Iio 0) = 0`) whose mean `m = ∫⁻ x, ENNReal.ofReal x ∂μ` is positive and
finite. Let `T 0` have the equilibrium residual law of `μ` (`equilibriumResidualMeasure μ`, with
density `μ (t, ∞) / m` on `[0, ∞)`), let `T (n + 1)` have the law `μ` for every `n`, and let the
`T n` be independent. Then for every `t ≥ 0` the expected number of arrivals in `[0, t]`, of the
counting process with first arrival `T 0` and later interarrival times `T 1, T 2, …`, is
`t / m`. -/
theorem lintegral_count_of_hasLaw_equilibriumResidualMeasure {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hm₀ : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hm₁ : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) {T : ℕ → Ω → ℝ}
    (h0 : HasLaw (T 0) (equilibriumResidualMeasure μ) P) (hT : ∀ n, HasLaw (T (n + 1)) μ P)
    (hind : iIndepFun T P) (t : ℝ≥0) :
    ∫⁻ ω, (PoissonProcess.count T t ω : ℝ≥0∞) ∂P = t / ∫⁻ x, ENNReal.ofReal x ∂μ := by
  set m := ∫⁻ x, ENNReal.ofReal x ∂μ with hm
  have : IsProbabilityMeasure (equilibriumResidualMeasure μ) :=
    ⟨equilibriumResidualMeasure_univ hμ hm₀ hm₁⟩
  have : IsProbabilityMeasure P := h0.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hT 0).map_eq ▸ inferInstance
  have hμ₀ : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact hμ
  -- The interarrival times after the first arrival are nonnegative.
  have hgap : ∀ᵐ ω ∂P, ∀ i, 0 ≤ T (i + 1) ω := ae_all_iff.2 fun i ↦
    (ae_map_iff (hT i).aemeasurable measurableSet_Ici).1 ((hT i).map_eq ▸ hμ₀)
  -- `R n = T 1 + ⋯ + T n`.
  set R : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, T (i + 1) ω with hR
  have hRm (n : ℕ) : AEMeasurable (R n) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hT i).aemeasurable
  have hRsucc (n : ℕ) (ω : Ω) : R (n + 1) ω = R n ω + T (n + 1) ω := Finset.sum_range_succ _ _
  have hS (n : ℕ) (ω : Ω) : PoissonProcess.arrivalTime T (n + 1) ω = T 0 ω + R n ω := by
    simp only [PoissonProcess.arrivalTime, hR, Finset.sum_range_succ', add_comm]
  have hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ R n ω := by
    filter_upwards [hgap] with ω hω
    exact monotone_nat_of_le_succ fun n ↦ by
      rw [hRsucc]
      exact le_add_of_nonneg_right (hω n)
  have hR₀ : ∀ᵐ ω ∂P, ∀ n, 0 ≤ R n ω := by
    filter_upwards [hgap] with ω hω n
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have htend := ae_tendsto_sum_atTop hμ hm₀ hm₁ hT hind
  -- Independence of `T 0` and `R n`, and of `R n` and `T (n + 1)`.
  have hTm (i : ℕ) : AEMeasurable (T i) P := by
    cases i with
    | zero => exact h0.aemeasurable
    | succ i => exact (hT i).aemeasurable
  have hsumR (n : ℕ) : (∑ j ∈ (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩, T j) = R n := by
    ext ω
    simp [hR, Finset.sum_apply]
  have hDR (n : ℕ) : IndepFun (T 0) (R n) P := by
    have := hind.indepFun_finsetSum_of_notMem₀ hTm
      (s := (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩) (i := 0) (by simp)
    rw [hsumR] at this
    exact this.symm
  have hRT (n : ℕ) : IndepFun (R n) (T (n + 1)) P := by
    have := hind.indepFun_finsetSum_of_notMem₀ hTm
      (s := (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩) (i := n + 1) (by simp)
    rwa [hsumR] at this
  -- The expected count is the sum of the probabilities that the arrivals lie in `[0, t]`.
  have hcount : ∫⁻ ω, (PoissonProcess.count T t ω : ℝ≥0∞) ∂P =
      ∑' n, P {ω | T 0 ω + R n ω ≤ t} := by
    have hnull (n : ℕ) : NullMeasurableSet {ω | T 0 ω + R n ω ≤ t} P :=
      nullMeasurableSet_le (h0.aemeasurable.add (hRm n)) aemeasurable_const
    have hae (n : ℕ) : AEMeasurable
        ({ω | T 0 ω + R n ω ≤ t}.indicator (1 : Ω → ℝ≥0∞)) P :=
      aemeasurable_one.indicator₀ (hnull n)
    simp_rw [← lintegral_indicator_one₀ (hnull _)]
    rw [← lintegral_tsum hae]
    refine lintegral_congr_ae ?_
    filter_upwards [htend] with ω hω
    have hω' : Tendsto (fun n ↦ T 0 ω + R n ω) atTop atTop := tendsto_atTop_add_const_left _ _ hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω'.eventually_gt_atTop (t : ℝ))
    have hfin : {n : ℕ | PoissonProcess.arrivalTime T (n + 1) ω ≤ t}.Finite := by
      refine (finite_Iio N).subset fun n hn ↦ ?_
      by_contra hnN
      have := hN n (not_lt.1 hnN)
      simp only [mem_ofPred_eq, hS] at hn
      linarith
    rw [PoissonProcess.count, ← ENat.toENNReal_coe, hfin.cast_ncard_eq, ← ENNReal.tsum_set_one]
    refine (tsum_subtype _ (fun _ ↦ (1 : ℝ≥0∞))).trans (tsum_congr fun n ↦ ?_)
    simp [indicator, hS]
  -- The key identity for each arrival, summed over the arrivals.
  have hwin (n : ℕ) : m * P {ω | T 0 ω + R n ω ≤ t} =
      ∫⁻ y in Icc 0 (t : ℝ), P {ω | R n ω ≤ y ∧ y < R (n + 1) ω} := by
    simp_rw [hRsucc]
    exact mean_mul_measure_add_le hm₀ hm₁ h0 (hT n) (hRm n)
      (by filter_upwards [hR₀] with ω hω using hω n) (hDR n) (hRT n) t
  -- Each window probability is a difference of two nondecreasing functions of `y`.
  have hwm (n : ℕ) : Measurable fun y : ℝ ↦ P {ω | R n ω ≤ y ∧ y < R (n + 1) ω} := by
    have hdiff (y : ℝ) : P {ω | R n ω ≤ y ∧ y < R (n + 1) ω} =
        P {ω | R n ω ≤ y} - P {ω | max (R n ω) (R (n + 1) ω) ≤ y} := by
      rw [← measure_sdiff (fun ω hω ↦ (le_max_left _ _).trans hω)
        (nullMeasurableSet_le ((hRm n).max (hRm (n + 1))) aemeasurable_const)
        (measure_ne_top _ _)]
      congr 1
      ext ω
      simp only [mem_ofPred_eq, Set.mem_sdiff, max_le_iff, not_and, not_le]
      exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
    simp_rw [hdiff]
    exact (Monotone.measurable fun a b hab ↦ measure_mono fun ω hω ↦ le_trans hω hab).sub
      (Monotone.measurable fun a b hab ↦ measure_mono fun ω hω ↦ le_trans hω hab)
  have hmain : m * ∫⁻ ω, (PoissonProcess.count T t ω : ℝ≥0∞) ∂P = t := by
    rw [hcount, ← ENNReal.tsum_mul_left]
    simp_rw [hwin]
    rw [← lintegral_tsum fun n ↦ (hwm n).aemeasurable]
    rw [setLIntegral_congr_fun measurableSet_Icc fun y hy ↦
      tsum_measure_window hRm (fun ω ↦ by simp [hR]) hmono htend hy.1]
    simp
  rw [← hmain, mul_comm, ENNReal.mul_div_cancel_right hm₀.ne' hm₁.ne]

/-- **Expected number of points of a thinning.** Let `N` be a counting process and `B` marks, with
`N t` and every `B i` almost everywhere measurable, such that every `B i` is `true` with
probability `p` and is independent of `N t`. The thinning `PoissonProcess.thinning N B t`, which
keeps the `i`-th point of `N` in `[0, t]` iff `B i`, has expectation `p E[N t]`. -/
theorem PoissonProcess.lintegral_thinning {N : ℝ≥0 → Ω → ℕ} {B : ℕ → Ω → Bool} {p : ℝ≥0∞}
    {t : ℝ≥0} (hN : AEMeasurable (N t) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hp : ∀ i, P {ω | B i ω = true} = p) (hind : ∀ i, IndepFun (N t) (B i) P) :
    ∫⁻ ω, (PoissonProcess.thinning N B t ω : ℝ≥0∞) ∂P = p * ∫⁻ ω, (N t ω : ℝ≥0∞) ∂P := by
  -- A natural number, and the number of marked indices below it, as series of indicators.
  have hnat (n : ℕ) : (n : ℝ≥0∞) = ∑' i, if i < n then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range n) fun i hi ↦ by simpa using hi]
    simp [Finset.sum_boole, Finset.filter_true_of_mem fun i hi ↦ Finset.mem_range.1 hi]
  have hthin (ω : Ω) : (PoissonProcess.thinning N B t ω : ℝ≥0∞) =
      ∑' i, if i < N t ω ∧ B i ω = true then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range (N t ω)) fun i hi ↦ by simp_all]
    simp only [PoissonProcess.thinning, Finset.sum_boole, Nat.cast_inj]
    congr 1
    exact Finset.filter_congr fun i hi ↦ by simp [Finset.mem_range.1 hi]
  have hnull₁ (i : ℕ) : NullMeasurableSet {ω | i < N t ω} P :=
    nullMeasurableSet_lt aemeasurable_const hN
  have hnull₂ (i : ℕ) : NullMeasurableSet {ω | i < N t ω ∧ B i ω = true} P :=
    (hnull₁ i).inter ((hB i).nullMeasurable (measurableSet_singleton true))
  have hset₁ (i : ℕ) : (fun ω ↦ if i < N t ω then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω}.indicator 1 := by
    ext ω
    simp [indicator]
  have hset₂ (i : ℕ) : (fun ω ↦ if i < N t ω ∧ B i ω = true then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω ∧ B i ω = true}.indicator 1 := by
    ext ω
    simp [indicator]
  simp_rw [hthin, hnat (N t _)]
  rw [lintegral_tsum fun i ↦ by rw [hset₂]; exact aemeasurable_one.indicator₀ (hnull₂ i),
    lintegral_tsum fun i ↦ by rw [hset₁]; exact aemeasurable_one.indicator₀ (hnull₁ i),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [show (fun ω ↦ if i < N t ω ∧ B i ω = true then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω ∧ B i ω = true}.indicator 1 from hset₂ i, hset₁,
    lintegral_indicator_one₀ (hnull₂ i), lintegral_indicator_one₀ (hnull₁ i)]
  have := (hind i).measure_inter_preimage_eq_mul (Ioi i) {true} measurableSet_Ioi
    (measurableSet_singleton true)
  simp only [preimage, mem_Ioi, mem_singleton_iff] at this
  rw [show {ω | i < N t ω ∧ B i ω = true} = {ω | i < N t ω} ∩ {ω | B i ω = true} from rfl,
    this, hp, mul_comm]

end ProbabilityTheory
