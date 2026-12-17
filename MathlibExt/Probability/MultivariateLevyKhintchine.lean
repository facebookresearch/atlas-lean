/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import MathlibExt.Probability.InfinitelyDivisible
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.CharFunTaylorBounds
import MathlibExt.Probability.LevyContinuity
import MathlibExt.Probability.LevyKhintchin
import MathlibExt.Probability.LevyKhintchinUniqueness

/-!
# Multivariate Lévy–Khintchine representation

We use the hard truncation at the closed unit ball. To construct convolution roots, we combine
a Gaussian law with compensated compound Poisson laws and apply Lévy's continuity theorem.
For finite jump intensity, the compound Poisson exponent comes from a limit of convolution
powers of Bernoulli jump laws.

Conversely, projection to each real line shows that an infinitely divisible law has a nonzero
characteristic function. For its continuous logarithm `L` normalized at zero, each symmetric
second difference is the characteristic function of a finite measure. These measures agree
after weighting by `1 - cos ⟪h, x⟫` in the other direction, since second differences commute.
The steps `eᵢ` and `√2 eᵢ` together detect every nonzero point, as in the scalar uniqueness
argument in `MathlibExt.Probability.LevyKhintchinUniqueness`. Off the origin this recovers the
jump measure; averaging the cosine deficits against a standard Gaussian gives its moment bound.
At the origin the remaining masses give a positive quadratic form by polarization; the imaginary
part of the remaining exponent is linear.
-/

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal MeasureTheory Topology InnerProductSpace

namespace WantedExt.Probability.MultivariateLevyKhintchine

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private noncomputable def wave (t x : V d) : ℂ := Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I)

private lemma wave_norm (t x : V d) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma charFun_wave (μ : Measure (V d)) (t : V d) : charFun μ t = ∫ x, wave t x ∂μ := by
  simp only [charFun_apply, wave, real_inner_comm t]

private noncomputable def cut (x : V d) : V d := Set.indicator {y : V d | ‖y‖ ≤ 1} id x

private lemma cut_meas : StronglyMeasurable (cut (d := d)) :=
  stronglyMeasurable_id.indicator (isClosed_le continuous_norm continuous_const).measurableSet

private lemma cut_bound (x : V d) : ‖cut x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1 <;> simp [cut, *]

private lemma cut_int (μ : Measure (V d)) [IsFiniteMeasure μ] : Integrable cut μ :=
  Integrable.of_bound cut_meas.aestronglyMeasurable 1 (ae_of_all _ cut_bound)

private noncomputable def jump (t x : V d) : ℂ := wave t x - 1 - (⟪t, cut x⟫_ℝ : ℂ) * Complex.I

private noncomputable def exponent (b : V d) (A : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (V d)) (t : V d) : ℂ :=
  (⟪b, t⟫_ℝ : ℂ) * Complex.I - (⟪t, A.toEuclideanLin t⟫_ℝ : ℂ) / 2 + ∫ x, jump t x ∂ν

private lemma moment_int {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) :
    Integrable (fun x : V d ↦ min 1 (‖x‖ ^ 2)) ν := by
  refine ⟨(by fun_prop : Continuous (fun x : V d ↦ min 1 (‖x‖ ^ 2))).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all ν fun x ↦ by dsimp; positivity)).2 hν

private lemma jump_bound {R : ℝ} {t : V d} (ht : ‖t‖ ≤ R) (x : V d) :
    ‖jump t x‖ ≤ max 2 (R ^ 2) * min 1 (‖x‖ ^ 2) := by
  by_cases hx : ‖x‖ ≤ 1
  · have hx' : ‖x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
    simp only [jump, wave, cut, Set.indicator_of_mem (show x ∈ {y : V d | ‖y‖ ≤ 1} from hx),
      id_eq, min_eq_right hx']
    calc
      _ ≤ ⟪t, x⟫_ℝ ^ 2 :=
        MathlibExt.Probability.CharFunTaylorBounds.norm_exp_ofReal_mul_I_sub_one_sub_le _
      _ ≤ (R * ‖x‖) ^ 2 := by
        rw [← sq_abs ⟪t, x⟫_ℝ]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm t x).trans
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) _
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_max_right _ _
  · have hx' : 1 ≤ ‖x‖ ^ 2 := by nlinarith [lt_of_not_ge hx, sq_nonneg (‖x‖ - 1)]
    simp only [jump, cut, Set.indicator_of_notMem (show x ∉ {y : V d | ‖y‖ ≤ 1} from hx),
      inner_zero_right, Complex.ofReal_zero, zero_mul, sub_zero, min_eq_left hx', mul_one]
    calc
      _ ≤ ‖wave t x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [wave_norm, norm_one]
        exact (by norm_num : (1 : ℝ) + 1 = 2).le.trans (le_max_left _ _)

private lemma jump_meas (t : V d) : StronglyMeasurable (jump t) := by
  have hm := cut_meas (d := d)
  unfold jump wave
  have he : Continuous (fun x : V d ↦ Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
  have hl : Continuous (fun y : V d ↦ (⟪t, y⟫_ℝ : ℂ) * Complex.I) := by fun_prop
  exact (he.stronglyMeasurable.sub stronglyMeasurable_const).sub (hl.comp_stronglyMeasurable hm)

private lemma jump_int {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) (t : V d) : Integrable (jump t) ν :=
  ((moment_int hν).const_mul _).mono' (jump_meas t).aestronglyMeasurable
    (ae_of_all _ (jump_bound (le_refl ‖t‖)))

private lemma exponent_cont (b : V d) (A : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) : Continuous (exponent b A ν) := by
  have hc : Continuous fun t : V d ↦ ∫ x, jump t x ∂ν := by
    rw [continuous_iff_continuousAt]
    intro t
    apply continuousAt_of_dominated (bound := fun x : V d ↦ max 2 ((‖t‖ + 1) ^ 2) * min 1 (‖x‖ ^ 2))
    · exact .of_forall fun u ↦ (jump_meas u).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with u hu
      have hnorm : ‖u‖ ≤ ‖t‖ + 1 := by
        linarith [norm_sub_norm_le u t, Metric.mem_ball.mp hu, dist_eq_norm u t]
      exact ae_of_all _ (jump_bound hnorm)
    · exact (moment_int hν).const_mul _
    · exact ae_of_all _ fun x ↦ by unfold jump wave; fun_prop
  have hA := A.toEuclideanLin.continuous_of_finiteDimensional
  unfold exponent
  fun_prop

/-! ### Compensated compound Poisson approximation -/

private lemma charFun_power {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (p : Measure F) [IsProbabilityMeasure p] (n : ℕ) (t : F) :
    charFun (p.convPow n) t = charFun p t ^ n := by
  induction n with
  | zero => simp [Measure.convPow_zero, charFun_dirac]
  | succ k ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := p) k
    simp only [Measure.convPow_succ, charFun_conv, ih, pow_succ]

/-- For a finite jump intensity, approximate a compound Poisson law by sums of independent
trials. One trial has jump intensity `ρ/N` and otherwise stays at zero. -/
private lemma finite_jump_law (ρ : Measure (V d)) [IsFiniteMeasure ρ] :
    ∃ p : ProbabilityMeasure (V d), ∀ t, charFun (p : Measure _) t =
      Complex.exp (charFun ρ t - (ρ.real Set.univ : ℂ)) := by
  let a := ρ.real Set.univ
  let N (k : ℕ) := k + (⌈a⌉₊ + 1)
  have hN (k) : 0 < (N k : ℝ) := by dsimp [N]; positivity
  have hle (k) : a ≤ (N k : ℝ) := by
    have h := Nat.le_ceil a
    dsimp only [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  let c (k : ℕ) := (N k : ℝ)⁻¹
  let q (k : ℕ) := (1 - c k * a).toNNReal • Measure.dirac (0 : V d) + (c k).toNNReal • ρ
  have hc (k) : 0 ≤ c k := (inv_pos.mpr (hN k)).le
  have hd (k) : 0 ≤ 1 - c k * a := by
    rw [sub_nonneg, show c k * a = a / (N k : ℝ) by simp [c, div_eq_inv_mul]]
    exact (div_le_one (hN k)).mpr (hle k)
  have hq (k) : IsProbabilityMeasure (q k) := by
    constructor
    simp only [q, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      ENNReal.smul_def, smul_eq_mul, mul_one]
    change ENNReal.ofReal (1 - c k * a) + ENNReal.ofReal (c k) * ρ Set.univ = 1
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    rw [show ρ Set.univ = ENNReal.ofReal a from (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
      ← ENNReal.ofReal_mul (hc k), ← ENNReal.ofReal_add (hd k) (mul_nonneg (hc k) ha)]
    simp
  have hchar (k t) : charFun (q k) t = 1 + (charFun ρ t - a) / (N k : ℂ) := by
    rw [charFun_eq_integral_innerProbChar]
    dsimp only [q]
    rw [integral_add_measure ((BoundedContinuousFunction.innerProbChar t).integrable _)
        ((BoundedContinuousFunction.innerProbChar t).integrable _),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      ← charFun_eq_integral_innerProbChar, ← charFun_eq_integral_innerProbChar, charFun_dirac]
    simp [c, NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (hd k),
      Real.coe_toNNReal _ (hc k), div_eq_mul_inv]
    ring
  let p (k : ℕ) : ProbabilityMeasure (V d) :=
    ⟨(q k).convPow (N k), Measure.isProbabilityMeasure_convPow _⟩
  have hlim (t : V d) : Tendsto (fun k ↦ charFun (p k : Measure _) t) atTop
      (𝓝 (Complex.exp (charFun ρ t - a))) := by
    change Tendsto (fun k ↦ charFun ((q k).convPow (N k)) t) _ _
    simp_rw [charFun_power, hchar]
    exact (Complex.tendsto_one_add_div_pow_exp _).comp (tendsto_add_atTop_nat _)
  obtain ⟨p₀, hp₀, -⟩ := MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun
    hlim (Complex.continuous_exp.comp
      ((MeasureTheory.continuous_charFun (μ := ρ)).sub continuous_const)).continuousAt
  exact ⟨p₀, fun t ↦ (hp₀ t).symm⟩

private lemma wave_int (ρ : Measure (V d)) [IsFiniteMeasure ρ] (t : V d) :
    Integrable (wave t) ρ := by
  apply Integrable.of_bound (C := 1)
  · exact (by unfold wave; fun_prop : Continuous (wave t)).aestronglyMeasurable
  · exact ae_of_all _ fun x ↦ (wave_norm t x).le

private lemma truncated_finite {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (ν.restrict {x | r < ‖x‖}) := by
  let a := min 1 (r ^ 2)
  have ha : 0 < a := lt_min zero_lt_one (sq_pos_of_pos hr)
  have hne := (ENNReal.ofReal_pos.mpr ha).ne'
  constructor
  rw [Measure.restrict_apply_univ]
  calc
    _ ≤ ν {x | ENNReal.ofReal a ≤ ENNReal.ofReal (min 1 (‖x‖ ^ 2))} := by
      refine measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ ?_)
      exact pow_le_pow_left₀ hr.le (show r < ‖x‖ from hx).le _
    _ ≤ _ := meas_ge_le_lintegral_div (by fun_prop) hne ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.div_lt_top hν.ne hne

private lemma gauss_char (b t : V d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    charFun (multivariateGaussian b A) t = Complex.exp
      ((⟪b,t⟫_ℝ : ℂ) * Complex.I - (⟪t, A.toEuclideanLin t⟫_ℝ : ℂ) / 2) := by
  rw [charFun_multivariateGaussian hA, real_inner_comm b t]
  congr 3
  apply congrArg Complex.ofReal
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma exists_finite_law (b : V d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (ρ : Measure (V d)) [IsFiniteMeasure ρ] :
    ∃ p : ProbabilityMeasure (V d), ∀ t, charFun (p : Measure _) t =
      Complex.exp (exponent b A ρ t) := by
  let m : V d := ∫ x, cut x ∂ρ
  obtain ⟨p, hp⟩ := finite_jump_law ρ
  refine ⟨⟨multivariateGaussian (b - m) A ∗ (p : Measure (V d)), inferInstance⟩, fun t ↦ ?_⟩
  change charFun (_ ∗ _) t = _
  rw [charFun_conv, gauss_char _ _ hA, hp, ← Complex.exp_add,
    charFun_wave, exponent, inner_sub_left]
  have hlin : Integrable (fun x : V d ↦ (⟪t, cut x⟫_ℝ : ℂ) * Complex.I) ρ := by
    exact ((cut_int ρ).const_inner t).ofReal.mul_const _
  have hm : ∫ x, ⟪t, cut x⟫_ℝ ∂ρ = ⟪m, t⟫_ℝ :=
    by
    calc
      _ = ⟪t, m⟫_ℝ := (innerSL ℝ t).integral_comp_comm (cut_int ρ)
      _ = _ := real_inner_comm m t
  have hw : Integrable (fun x ↦ wave t x - 1) ρ := (wave_int ρ t).sub (integrable_const 1)
  unfold jump
  rw [integral_sub hw hlin,
    integral_sub (wave_int ρ t) (integrable_const 1), integral_mul_const,
    integral_complex_ofReal, hm, integral_const, Complex.real_smul]
  congr 1
  push_cast
  ring

private noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma truncated_integral_tendsto {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) (t : V d) :
    Tendsto (fun n ↦ ∫ x, jump t x ∂ν.restrict {x | radius n < ‖x‖}) atTop
      (𝓝 (∫ x, jump t x ∂ν)) := by
  let s (n : ℕ) := {x : V d | radius n < ‖x‖}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  change Tendsto (fun n ↦ ∫ x in s n, jump t x ∂ν) _ _
  simp_rw [← integral_indicator (hs _)]
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖jump t x‖)
  · exact fun n ↦ ((jump_meas t).indicator (hs n)).aestronglyMeasurable
  · exact (jump_int hν t).norm
  · exact fun n ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ s n <;> simp [hx]
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x = 0
    · subst x
      simp [jump, wave, cut, Set.indicator_apply]
    · have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (norm_pos_iff.mpr hx))
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      exact (Set.indicator_of_mem (f := jump t) (show x ∈ s n from hn)).symm

private lemma exists_law (b : V d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {ν : Measure (V d)} (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) :
    ∃ p : ProbabilityMeasure (V d), ∀ t, charFun (p : Measure _) t =
      Complex.exp (exponent b A ν t) := by
  let ρ (n : ℕ) := ν.restrict {x | radius n < ‖x‖}
  have (n : ℕ) : IsFiniteMeasure (ρ n) := truncated_finite hν (by unfold radius; positivity)
  choose p hp using fun n ↦ exists_finite_law b hA (ρ n)
  have hlim (t : V d) : Tendsto (fun n ↦ charFun (p n : Measure (V d)) t) atTop
      (𝓝 (Complex.exp (exponent b A ν t))) := by
    simp_rw [hp]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (truncated_integral_tendsto hν t))
  obtain ⟨p₀, hc, -⟩ := MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun
    hlim (Complex.continuous_exp.comp (exponent_cont b A hν)).continuousAt
  exact ⟨p₀, fun t ↦ (hc t).symm⟩

private lemma id_of_exponent {μ : Measure (V d)} [IsProbabilityMeasure μ] (b : V d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞)
    (hc : ∀ t, charFun μ t = Complex.exp (exponent b A ν t)) : μ.IsInfinitelyDivisible := by
  intro n hn
  let c : ℝ := (n : ℝ)⁻¹
  have hcn : 0 ≤ c := inv_nonneg.mpr n.cast_nonneg
  have hscale : (c • A).PosSemidef := hA.smul hcn
  have hm : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂(ENNReal.ofReal c • ν) < ∞ := by
    rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν
  obtain ⟨p, hp⟩ := exists_law (c • b) hscale hm
  refine ⟨p, inferInstance, ?_⟩
  have := Measure.isProbabilityMeasure_convPow (ν := (p : Measure (V d))) n
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [hc, charFun_power, hp, ← Complex.exp_nat_mul]
  have hlin : (c • A).toEuclideanLin t = c • A.toEuclideanLin t := by
    change WithLp.toLp 2 ((c • A).mulVec t.ofLp) = _
    rw [Matrix.smul_mulVec]; rfl
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold exponent
  rw [hlin, real_inner_smul_left, real_inner_smul_right, integral_smul_measure,
    ENNReal.toReal_ofReal hcn, Complex.real_smul]
  congr 1
  dsimp only [c]
  push_cast
  field_simp

/-! ### The normalized logarithm of an infinitely divisible law -/

private lemma projection_char (μ : Measure (V d)) (u : V d) (s : ℝ) :
    charFun (μ.map (fun x ↦ ⟪u,x⟫_ℝ)) s = charFun μ (s • u) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_wave]
  apply integral_congr_ae
  exact ae_of_all μ fun x ↦ by simp [wave, real_inner_smul_left]

private lemma id_projection {μ : Measure (V d)} (hμ : μ.IsInfinitelyDivisible) (u : V d) :
    (μ.map (fun x ↦ ⟪u,x⟫_ℝ)).IsInfinitelyDivisible := by
  have := hμ.isProbabilityMeasure
  intro n hn
  obtain ⟨ρ, hρ, heq⟩ := hμ n hn
  let p := ρ.map (fun x ↦ ⟪u,x⟫_ℝ)
  have : IsProbabilityMeasure p :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨p, inferInstance, ?_⟩
  have := Measure.isProbabilityMeasure_convPow (ν := p) n
  refine Measure.ext_of_charFun (funext fun s ↦ ?_)
  rw [projection_char, heq, charFun_power, charFun_power, projection_char]

private lemma char_ne_zero {μ : Measure (V d)} (hμ : μ.IsInfinitelyDivisible) (u : V d) :
    charFun μ u ≠ 0 := by
  let p := μ.map (fun x ↦ ⟪u,x⟫_ℝ)
  have hp : p.IsInfinitelyDivisible := id_projection hμ u
  obtain ⟨_, _, _, _, _, _, hc⟩ := (MetaMathlibExt.levy_Khintchin p hp.isProbabilityMeasure).mp hp
  simpa only [p, projection_char, one_smul] using
    (show charFun p 1 ≠ 0 by rw [hc]; exact Complex.exp_ne_zero _)

private lemma distinguished_log {μ : Measure (V d)} [IsProbabilityMeasure μ]
    (hz : ∀ t, charFun μ t ≠ 0) : ∃ L : V d → ℂ, Continuous L ∧ L 0 = 0 ∧
      ∀ t, Complex.exp (L t) = charFun μ t := by
  have hU : IsSimplyConnected (Set.univ : Set (V d)) :=
    (Homeomorph.Set.univ (V d)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have hne : 0 ∉ charFun μ '' (Set.univ : Set (V d)) := by
    rintro ⟨t, -, ht⟩
    exact hz t ht
  obtain ⟨l, hl, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ
    (MeasureTheory.continuous_charFun (μ := μ)).continuousOn hne
  have hc (t) : Complex.exp (l t) = charFun μ t := he (Set.mem_univ t)
  refine ⟨fun t ↦ l t - l 0, (continuousOn_univ.mp hl).sub continuous_const, sub_self _, fun t ↦ ?_⟩
  rw [Complex.exp_sub, hc, hc]; simp

private lemma charFun_root_eq_exp_div {μ ρ : Measure (V d)} [IsProbabilityMeasure ρ]
    {L : V d → ℂ} (hL : Continuous L) (h0 : L 0 = 0)
    (he : ∀ t, Complex.exp (L t) = charFun μ t) {n : ℕ} (hn : n ≠ 0)
    (hp : ∀ t, charFun μ t = charFun ρ t ^ n) (t : V d) :
    charFun ρ t = Complex.exp (L t / (n : ℝ)) := by
  have hz (x : V d) : charFun ρ x ≠ 0 := fun hx ↦ Complex.exp_ne_zero (L x) (by
    rw [he, hp, hx, zero_pow hn])
  obtain ⟨K, hK, hK0, hKe⟩ := distinguished_log hz
  have hlog : (fun x ↦ (n : ℂ) * K x) = L := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (continuous_const.mul hK) hL
      ?_ 0 (by simp [hK0, h0])
    exact funext fun x ↦ Subtype.ext (by simp [Complex.exp_nat_mul, hKe, he, hp])
  rw [← hKe, ← congrFun hlog t]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hn]

/-! ### Second differences and identification of the triplet -/

private noncomputable def diff₂ (f : V d → ℂ) (h t : V d) : ℂ :=
  f t - (f (t + h) + f (t - h)) / 2

private noncomputable def wt (h x : V d) : ℝ≥0 := (1 - Real.cos ⟪h,x⟫_ℝ).toNNReal

private lemma wt_val (h x : V d) : (wt h x : ℝ) = 1 - Real.cos ⟪h,x⟫_ℝ :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (Real.cos_le_one _))

private lemma wt_cont (h : V d) : Continuous (wt h) := by unfold wt; fun_prop

private noncomputable def tilt (ν : Measure (V d)) (h : V d) :=
  ν.withDensity fun x ↦ (wt h x : ℝ≥0∞)

private lemma tilt_char (ν : Measure (V d)) (h t : V d) :
    charFun (tilt ν h) t = ∫ x, (wt h x : ℂ) * wave t x ∂ν := by
  rw [charFun_wave, tilt, integral_withDensity_eq_integral_smul (wt_cont h).measurable]
  simp only [NNReal.smul_def, Complex.real_smul]

private lemma wave_diff (h t x : V d) : diff₂ (fun s ↦ wave s x) h t =
    (wt h x : ℂ) * wave t x := by
  have hcos := Complex.two_cos (⟪h,x⟫_ℝ : ℂ)
  rw [← Complex.ofReal_cos] at hcos
  simp only [diff₂, wave, sub_eq_add_neg, inner_add_left, inner_neg_left,
    Complex.ofReal_add, Complex.ofReal_neg, add_mul, Complex.exp_add]
  change _ = ((wt h x : ℝ) : ℂ) * _
  rw [wt_val, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (Complex.exp ((⟪t,x⟫_ℝ : ℂ) * Complex.I) / 2) * hcos

private lemma jump_diff (h t x : V d) : diff₂ (fun s ↦ jump s x) h t =
    (wt h x : ℂ) * wave t x := by
  rw [← wave_diff]
  simp only [diff₂, jump, inner_add_left, inner_sub_left]
  push_cast
  ring

private lemma tilt_finite {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) (h : V d) :
    IsFiniteMeasure (tilt ν h) := by
  have hJ := jump_int hν
  have hh : Integrable (fun x ↦ (wt h x : ℂ)) ν :=
    ((hJ 0).sub (((hJ (0 + h)).add (hJ (0 - h))).div_const 2)).congr <|
      ae_of_all _ fun x ↦ by simpa [diff₂, wave] using jump_diff h 0 x
  apply isFiniteMeasure_withDensity
  simpa [hasFiniteIntegral_iff_eNorm, eNorm_eq_nnNorm] using hh.hasFiniteIntegral.lt_top.ne

private lemma exponent_diff (b : V d) (A : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (V d)}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) (h t : V d) :
    diff₂ (exponent b A ν) h t = (⟪h,A.toEuclideanLin h⟫_ℝ : ℂ) / 2 + charFun (tilt ν h) t := by
  have hJ := jump_int hν
  have hsum : Integrable (fun x ↦ (jump (t + h) x + jump (t - h) x) / 2) ν :=
    ((hJ _).add (hJ _)).div_const 2
  have hj : (∫ x, jump t x ∂ν) - ((∫ x, jump (t + h) x ∂ν) + (∫ x, jump (t - h) x ∂ν)) / 2 =
      charFun (tilt ν h) t := by
    rw [tilt_char, ← integral_add (hJ _) (hJ _), ← integral_div, ← integral_sub (hJ _) hsum]
    exact integral_congr_ae (ae_of_all _ fun x ↦ jump_diff h t x)
  simp only [diff₂, exponent, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, ← hj]
  push_cast
  ring

private lemma quad_eq_dot (A : Matrix (Fin d) (Fin d) ℝ) (t : V d) :
    ⟪t,A.toEuclideanLin t⟫_ℝ = dotProduct t.ofLp (A.mulVec t.ofLp) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private noncomputable def detLaw (A : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (V d)) (h : V d) :=
  (⟪h,A.toEuclideanLin h⟫_ℝ / 2).toNNReal • Measure.dirac (0 : V d) + tilt ν h

private lemma det_char (b : V d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {ν : Measure (V d)} (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) (h t : V d) :
    charFun (detLaw A ν h) t = diff₂ (exponent b A ν) h t := by
  have := tilt_finite hν h
  have hpos : 0 ≤ ⟪h,A.toEuclideanLin h⟫_ℝ := by
    rw [quad_eq_dot]; simpa using hA.dotProduct_mulVec_nonneg h.ofLp
  rw [exponent_diff _ _ hν, detLaw, charFun_wave,
    integral_add_measure (wave_int _ _) (wave_int _ _),
    integral_smul_nnreal_measure, integral_dirac, charFun_wave]
  simp [wave, NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg hpos zero_le_two), Complex.real_smul]

private lemma det_eq {b b' : V d} {A A' : Matrix (Fin d) (Fin d) ℝ} {ν ν' : Measure (V d)}
    (hA : A.PosSemidef) (hA' : A'.PosSemidef)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞)
    (hν' : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν' < ∞)
    (heq : exponent b A ν = exponent b' A' ν') (h : V d) : detLaw A ν h = detLaw A' ν' h := by
  have := tilt_finite hν h
  have := tilt_finite hν' h
  have : IsFiniteMeasure (detLaw A ν h) := by unfold detLaw; infer_instance
  have : IsFiniteMeasure (detLaw A' ν' h) := by unfold detLaw; infer_instance
  apply Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [det_char b hA hν, det_char b' hA' hν', heq]

private lemma det_restrict (A : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (V d)}
    (hh : ν {0} = 0) (h : V d) : (detLaw A ν h).restrict {0}ᶜ = tilt ν h := by
  have hdirac : (Measure.dirac (0 : V d)).restrict {0}ᶜ = 0 :=
    Measure.restrict_eq_zero.mpr (by simp)
  have hν : ν.restrict {0}ᶜ = ν :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hh)
  rw [detLaw, Measure.restrict_add, Measure.restrict_smul, hdirac, smul_zero, zero_add,
    tilt, restrict_withDensity (measurableSet_singleton 0).compl, hν]

private lemma det_atom (A : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (V d)}
    (hh : ν {0} = 0) (h : V d) :
    detLaw A ν h {0} = ((⟪h,A.toEuclideanLin h⟫_ℝ / 2).toNNReal : ℝ≥0∞) := by
  rw [detLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem rfl, tilt,
    withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr hh,
    lintegral_zero_measure, add_zero, ENNReal.smul_def, smul_eq_mul, mul_one]

private lemma matrix_ext_quad {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h : ∀ x : V d, ⟪x,A.toEuclideanLin x⟫_ℝ = ⟪x,B.toEuclideanLin x⟫_ℝ) :
    A = B := by
  have hh (v : Fin d → ℝ) : v ⬝ᵥ A *ᵥ v = v ⬝ᵥ B *ᵥ v := by
    simpa only [quad_eq_dot] using h (WithLp.toLp 2 v)
  ext i j
  have he := hh (Pi.single i 1 + Pi.single j 1)
  have hi := hh (Pi.single i 1)
  have hj := hh (Pi.single j 1)
  simp [add_dotProduct, dotProduct_add, mulVec_add, mulVec_single, single_dotProduct] at he hi hj
  have h₁ : A j i = A i j := by simpa using hA.isHermitian.apply i j
  have h₂ : B j i = B i j := by simpa using hB.isHermitian.apply i j
  linarith

private noncomputable def basisVec (i : Fin d) : V d := EuclideanSpace.single i 1

private noncomputable def totalWt (x : V d) : ℝ≥0∞ :=
  ∑ i : Fin d, ((wt (basisVec i) x : ℝ≥0∞) + wt (Real.sqrt 2 • basisVec i) x)

private lemma wt_meas (h : V d) : Measurable (fun x ↦ (wt h x : ℝ≥0∞)) :=
  (wt_cont h).measurable.coe_nnreal_ennreal

private lemma totalWt_meas : Measurable (totalWt (d := d)) := by
  unfold totalWt
  exact Finset.measurable_sum _ fun i _ ↦ (wt_meas _).add (wt_meas _)

private lemma totalWt_finite (x : V d) : totalWt x ≠ ∞ := by
  simp [totalWt]

private lemma totalWt_ne_zero {x : V d} (hx : x ≠ 0) : totalWt x ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; simpa using h i)
  intro hz
  have ha : (wt (basisVec i) x : ℝ≥0∞) + wt (Real.sqrt 2 • basisVec i) x = 0 :=
    (le_zero_iff.mp (LE.le.trans (Finset.single_le_sum (f := fun j : Fin d ↦
      (wt (basisVec j) x : ℝ≥0∞) + wt (Real.sqrt 2 • basisVec j) x)
      (fun j _ ↦ bot_le) (Finset.mem_univ i)) (le_of_eq hz)))
  obtain ⟨h1, h2⟩ := add_eq_zero.mp ha
  have h1' := congrArg (fun y : ℝ≥0∞ ↦ y.toReal) h1
  have h2' := congrArg (fun y : ℝ≥0∞ ↦ y.toReal) h2
  simp only [ENNReal.coe_toReal, ENNReal.toReal_zero, wt_val, basisVec,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h1' h2'
  linarith [MathlibExt.Probability.LevyKhintchinUniqueness.density_pos hi]

private lemma sum_tilt_eq {ν ν' : Measure (V d)} (h : ∀ v, tilt ν v = tilt ν' v) :
    ν.withDensity totalWt = ν'.withDensity totalWt := by
  ext s hs
  have hw (v : V d) := congrArg (fun m : Measure (V d) ↦ m s) (h v)
  simp only [tilt, withDensity_apply _ hs] at hw
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  unfold totalWt
  let w (i : Fin d) (x : V d) := (wt (basisVec i) x : ℝ≥0∞) + wt (Real.sqrt 2 • basisVec i) x
  have hwmeas (i) : Measurable (w i) := (wt_meas _).add (wt_meas _)
  change (∫⁻ x in s, ∑ i, w i x ∂ν) = ∫⁻ x in s, ∑ i, w i x ∂ν'
  simp only [lintegral_finsetSum Finset.univ (f := w) (fun i _ ↦ hwmeas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [w]
  simp only [lintegral_add_left (wt_meas _), hw]

private lemma triplet_unique {b b' : V d} {A A' : Matrix (Fin d) (Fin d) ℝ} {ν ν' : Measure (V d)}
    (hA : A.PosSemidef) (hA' : A'.PosSemidef) (hn : ν {0} = 0) (hn' : ν' {0} = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞)
    (hν' : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν' < ∞)
    (hc : ∀ t, Complex.exp (exponent b A ν t) = Complex.exp (exponent b' A' ν' t)) :
    b = b' ∧ A = A' ∧ ν = ν' := by
  have heq : exponent b A ν = exponent b' A' ν' := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (exponent_cont _ _ hν)
      (exponent_cont _ _ hν') ?_ 0 (by simp [exponent, jump, wave])
    exact funext fun t ↦ Subtype.ext (hc t)
  have he := det_eq hA hA' hν hν' heq
  have hAA : A = A' := by
    apply matrix_ext_quad hA hA'
    intro x
    have ha := congrArg (fun m : Measure (V d) ↦ m {0}) (he x)
    simp only [det_atom A hn, det_atom A' hn', ENNReal.coe_inj] at ha
    have hp (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) :
        0 ≤ ⟪x,B.toEuclideanLin x⟫_ℝ / 2 := by
      apply div_nonneg _ zero_le_two
      rw [quad_eq_dot]
      simpa using hB.dotProduct_mulVec_nonneg x.ofLp
    linarith [(Real.toNNReal_eq_toNNReal_iff (hp A hA) (hp A' hA')).mp ha]
  have hNN : ν = ν' := by
    have htilt (h : V d) : tilt ν h = tilt ν' h := by
      rw [← det_restrict A hn, ← det_restrict A' hn', he]
    have hpos (μ : Measure (V d)) (hμ : μ {0} = 0) : ∀ᵐ x ∂μ, totalWt x ≠ 0 :=
      (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ hx ↦ totalWt_ne_zero (by simpa using hx)
    rw [← withDensity_inv_same totalWt_meas (hpos ν hn) (ae_of_all _ totalWt_finite),
      ← withDensity_inv_same totalWt_meas (hpos ν' hn') (ae_of_all _ totalWt_finite),
      sum_tilt_eq htilt]
  subst A' ν'
  refine ⟨?_, rfl, rfl⟩
  ext i
  have hb := congrArg Complex.im (congrFun heq (basisVec i))
  simp [exponent, basisVec, EuclideanSpace.inner_single_right] at hb
  linarith

/-! ### Finite measures representing second differences of the logarithm -/

private lemma finite_limit {m : ℕ → Measure (V d)} [∀ n, IsFiniteMeasure (m n)]
    {f : V d → ℂ} (hf : Continuous f)
    (hm : ∀ t, Tendsto (fun n ↦ charFun (m n) t) atTop (𝓝 (f t))) :
    ∃ m₀ : Measure (V d), IsFiniteMeasure m₀ ∧ charFun m₀ = f := by
  classical
  let a (n : ℕ) := (m n).real Set.univ
  have h0 (n) : charFun (m n) 0 = (a n : ℂ) := by simp [a, charFun_apply]
  have ha : Tendsto a atTop (𝓝 (f 0).re) := by
    simpa only [Function.comp_def, h0, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (hm 0)
  have hpos0 : 0 ≤ (f 0).re := ge_of_tendsto' ha fun _ ↦ ENNReal.toReal_nonneg
  rcases hpos0.eq_or_lt with hzero | hpos
  · refine ⟨0, inferInstance, funext fun t ↦ ?_⟩
    have ht : Tendsto (fun n ↦ ‖charFun (m n) t‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_charFun_le (μ := m n) t)
        (by simpa only [← hzero] using ha)
    have hz := tendsto_nhds_unique (hm t).norm ht
    simp [norm_eq_zero.mp hz]
  · let p (n : ℕ) : ProbabilityMeasure (V d) := if hs : m n Set.univ = 0 then
        ⟨Measure.dirac 0, inferInstance⟩ else
        ⟨(m n Set.univ)⁻¹ • m n, ⟨by simpa using ENNReal.inv_mul_cancel hs (measure_ne_top _ _)⟩⟩
    have hp (t : V d) : Tendsto (fun n ↦ charFun (p n : Measure (V d)) t) atTop
        (𝓝 (f t / (f 0).re)) := by
      apply ((hm t).div ha.ofReal (Complex.ofReal_ne_zero.mpr hpos.ne')).congr'
      filter_upwards [ha.eventually (lt_mem_nhds hpos)] with n hn
      have hs : m n Set.univ ≠ 0 := fun hz ↦ hn.ne' (by simp [a, Measure.real, hz])
      simp [p, hs, charFun_wave, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, a,
        Measure.real, div_eq_inv_mul]
    obtain ⟨p₀, hc, -⟩ := MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun hp
      (hf.div_const _).continuousAt
    let k := (f 0).re.toNNReal
    refine ⟨k • (p₀ : Measure (V d)), inferInstance, funext fun t ↦ ?_⟩
    rw [charFun_wave, integral_smul_nnreal_measure, ← charFun_wave, ← hc]
    simp only [k, NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ hpos.le]
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']

private lemma tilt_char_diff (m : Measure (V d)) [IsFiniteMeasure m] (h t : V d) :
    charFun (tilt m h) t = diff₂ (charFun m) h t := by
  rw [tilt_char]
  unfold diff₂
  simp_rw [charFun_wave]
  have hadd : Integrable (fun x ↦ (wave (t + h) x + wave (t - h) x) / 2) m :=
    ((wave_int m _).add (wave_int m _)).div_const _
  rw [← integral_add (wave_int m _) (wave_int m _), ← integral_div,
    ← integral_sub (wave_int m t) hadd]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (wave_diff h t x).symm)

private lemma root_diff_limit {μ : Measure (V d)}
    (hμ : μ.IsInfinitelyDivisible) {L : V d → ℂ} (hL : Continuous L) (h0 : L 0 = 0)
    (he : ∀ t, Complex.exp (L t) = charFun μ t) (h : V d) :
    ∃ m : Measure (V d), IsFiniteMeasure m ∧ charFun m = diff₂ L h := by
  choose ρ hp hpow using fun n : ℕ ↦ hμ (n + 1) (by omega)
  have hr (n t) := charFun_root_eq_exp_div (μ := μ) (ρ := ρ n) hL h0 he (Nat.succ_ne_zero n)
    (fun t ↦ by rw [hpow n, charFun_power]) t
  let k (n : ℕ) : ℝ≥0 := n + 1
  let m (n : ℕ) := k n • tilt (ρ n) h
  have htilt (n : ℕ) : IsFiniteMeasure (tilt (ρ n) h) := by
    apply tilt_finite
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ 1) fun x ↦ by
      simp) (by simp)
  have (n : ℕ) : IsFiniteMeasure (m n) := by dsimp [m]; infer_instance
  have ht (t : V d) : Tendsto (fun n ↦ (k n : ℂ) * (charFun (ρ n) t - 1)) atTop (𝓝 (L t)) := by
    have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (u * L t)) (L t) 0 := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_exp (0 * L t)).comp 0 ((hasDerivAt_id (0 : ℂ)).mul_const (L t))
    have hn : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
        (tendsto_add_atTop_nat 1), .of_forall fun n ↦
          inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
    simpa [hr, k, Function.comp_def, div_eq_inv_mul] using hd.tendsto_slope_zero.comp hn
  apply finite_limit (m := m)
  · unfold diff₂; fun_prop
  · intro t
    apply ((ht t).sub (((ht (t + h)).add (ht (t - h))).div_const 2)).congr'
    apply Eventually.of_forall
    intro n
    change _ = charFun (k n • tilt (ρ n) h) t
    rw [charFun_wave, integral_smul_nnreal_measure, ← charFun_wave, tilt_char_diff, diff₂]
    simp only [NNReal.smul_def, Complex.real_smul]
    ring

private lemma tilt_finite_of_finite (m : Measure (V d)) [IsFiniteMeasure m] (h : V d) :
    IsFiniteMeasure (tilt m h) := by
  apply tilt_finite
  exact lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ 1) (fun _ ↦ by simp)) (by simp)

private lemma glue_law {L : V d → ℂ} (M : V d → Measure (V d)) [∀ h, IsFiniteMeasure (M h)]
    (hM : ∀ h, charFun (M h) = diff₂ L h) :
    ∃ ν : Measure (V d), SFinite ν ∧ ν {0} = 0 ∧ ∀ h, (M h).restrict {0}ᶜ = tilt ν h := by
  have hswap (h k : V d) : tilt (M h) k = tilt (M k) h := by
    have := tilt_finite_of_finite (M h) k
    have := tilt_finite_of_finite (M k) h
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [tilt_char_diff, tilt_char_diff, hM, hM]
    unfold diff₂
    rw [show t + k + h = t + h + k by abel, show t + k - h = t - h + k by abel,
      show t - k + h = t + h - k by abel, show t - k - h = t - h - k by abel]
    ring
  let v (i : Fin d) := Real.sqrt 2 • basisVec i
  let N : Measure (V d) := ∑ i, (M (basisVec i) + M (v i))
  have : IsFiniteMeasure N := by dsimp [N]; infer_instance
  have hsum (h : V d) (s : Finset (Fin d)) :
      tilt (∑ i ∈ s, (M (basisVec i) + M (v i))) h =
        (M h).withDensity (fun x ↦ ∑ i ∈ s, ((wt (basisVec i) x : ℝ≥0∞) + wt (v i) x)) := by
    induction s using Finset.induction_on with
    | empty => simp [tilt]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hpair : Measurable (fun x ↦ (wt (basisVec i) x : ℝ≥0∞) + wt (v i) x) :=
        (wt_meas _).add (wt_meas _)
      have hadd (m n : Measure (V d)) : tilt (m + n) h = tilt m h + tilt n h :=
        withDensity_add_measure _ _ _
      rw [hadd, hadd, ih, hswap (basisVec i), hswap (v i)]
      unfold tilt
      rw [← withDensity_add_left (wt_meas (basisVec i))]
      exact (withDensity_add_left (μ := M h) hpair
        (fun x ↦ ∑ j ∈ s, ((wt (basisVec j) x : ℝ≥0∞) + wt (v j) x))).symm
  let U := ({0}ᶜ : Set (V d))
  have hU : MeasurableSet U := (measurableSet_singleton _).compl
  let ν := (N.restrict U).withDensity (totalWt (d := d))⁻¹
  have hn : ν {0} = 0 := by simp [ν, withDensity_apply, U]
  refine ⟨ν, inferInstance, hn, fun h ↦ ?_⟩
  have hz : ∀ᵐ x ∂(M h).restrict U, totalWt x ≠ 0 :=
    (ae_restrict_mem hU).mono fun x hx ↦ totalWt_ne_zero (by simpa [U] using hx)
  have hNt : tilt N h = (M h).withDensity totalWt := hsum h Finset.univ
  calc
    (M h).restrict U = (((M h).restrict U).withDensity totalWt).withDensity totalWt⁻¹ :=
      (withDensity_inv_same totalWt_meas hz (ae_of_all _ totalWt_finite)).symm
    _ = ((tilt N h).restrict U).withDensity totalWt⁻¹ := by rw [hNt, restrict_withDensity hU]
    _ = tilt ν h := by
      unfold tilt ν
      rw [restrict_withDensity hU, ← withDensity_mul _ (wt_meas _) totalWt_meas.inv,
        ← withDensity_mul _ totalWt_meas.inv (wt_meas _), mul_comm]

private lemma wt_nat_scale (n : ℕ) (h x : V d) :
    (wt ((n : ℝ) • h) x : ℝ) ≤ (n : ℝ) ^ 2 * wt h x := by
  have hs (y : V d) : ‖wave y x - 1‖ ^ 2 = 2 * (wt y x : ℝ) := by
    rw [wt_val, ← Complex.normSq_eq_norm_sq]
    simp [wave, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq ⟪y,x⟫_ℝ]
  have hw : wave ((n : ℝ) • h) x = (wave h x) ^ n := by
    unfold wave
    rw [real_inner_smul_left, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hg : ‖wave ((n : ℝ) • h) x - 1‖ ≤ (n : ℝ) * ‖wave h x - 1‖ := by
    rw [hw, ← geom_sum_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by simp [wave_norm])
  have hh := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [hs, mul_pow, hs] at hh
  linarith

private lemma gaussian_deficit (x : V d) :
    (∫⁻ h, (wt h x : ℝ≥0∞) ∂stdGaussian (V d)) = ENNReal.ofReal (1 - Real.exp (-‖x‖ ^ 2 / 2)) := by
  let G := stdGaussian (V d)
  have hcos : (∫ h, Real.cos ⟪h,x⟫_ℝ ∂G) = Real.exp (-‖x‖ ^ 2 / 2) := by
    calc
      _ = ∫ h, (wave x h).re ∂G := by
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        exact (congrArg Real.cos (real_inner_comm x h)).trans
          (Complex.exp_ofReal_mul_I_re ⟪x,h⟫_ℝ).symm
      _ = (∫ h, wave x h ∂G).re := integral_re (wave_int G x)
      _ = (charFun G x).re := congrArg Complex.re (charFun_wave G x).symm
      _ = _ := by
        change (charFun (stdGaussian (V d)) x).re = _
        rw [charFun_stdGaussian,
          show -(‖x‖ : ℂ) ^ 2 / 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) by norm_cast,
          ← Complex.ofReal_exp, Complex.ofReal_re]
  have hi : Integrable (fun h : V d ↦ Real.cos ⟪h,x⟫_ℝ) G :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun h ↦ Real.abs_cos_le_one _)
  have hi' : Integrable (fun h : V d ↦ 1 - Real.cos ⟪h,x⟫_ℝ) G := (integrable_const 1).sub hi
  change (∫⁻ h, ENNReal.ofReal (1 - Real.cos ⟪h,x⟫_ℝ) ∂G) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all G fun h ↦ sub_nonneg.mpr (Real.cos_le_one _)),
    integral_sub (integrable_const 1) hi, hcos]
  simp

private lemma truncated_le_gaussian {u : ℝ} (hu : 0 ≤ u) :
    min 1 u ≤ 3 * (1 - Real.exp (-u / 2)) := by
  have hp : 0 < 1 + u / 2 := by linarith
  have he : Real.exp (-u / 2) ≤ (1 + u / 2)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hp (by linarith [Real.add_one_le_exp (u / 2)])
  have h : min 1 u ≤ 3 * (1 - (1 + u / 2)⁻¹) := by
    field_simp [hp]
    rcases le_total u 1 with h | h
    · rw [min_eq_right h]; nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
    · rw [min_eq_left h]; linarith
  linarith

/-- The cosine deficits are bounded on the unit ball in frequency. Scaling by `n` costs at
most `n²`, so their integral is bounded by a Gaussian-integrable quadratic on the whole space. -/
private lemma moment_of_tilts {ν : Measure (V d)} [SFinite ν] {L : V d → ℂ} (hL : Continuous L)
    (M : V d → Measure (V d)) [∀ h, IsFiniteMeasure (M h)] (hm : ∀ h, charFun (M h) = diff₂ L h)
    (hν : ∀ h, (M h).restrict {0}ᶜ = tilt ν h) :
    ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞ := by
  let F (h : V d) := ∫⁻ x, (wt h x : ℝ≥0∞) ∂ν
  let m (h : V d) := (diff₂ L h 0).re
  have hmass (h) : F h ≤ ENNReal.ofReal (m h) := by
    have hh : (M h).real Set.univ = m h := by
      simpa [m, charFun_apply] using congrArg Complex.re (congrFun (hm h) 0)
    rw [← hh, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have he : tilt ν h Set.univ = F h := by simp [F, tilt, withDensity_apply]
    rw [← he, ← hν]; exact Measure.restrict_le_self _
  have hmc : Continuous m := by unfold m diff₂; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : V d) 1).exists_bound_of_continuousOn hmc.continuousOn
  have hbound (h : V d) : F h ≤ ENNReal.ofReal (8 * |C| * (1 + ‖h‖ ^ 2)) := by
    let n := ⌈‖h‖⌉₊ + 1
    have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
    let k := (n : ℝ)⁻¹ • h
    have hnk : (n : ℝ) • k = h := by simp [k, smul_smul, hn.ne']
    have hk : k ∈ Metric.closedBall (0 : V d) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        ← div_eq_inv_mul, div_le_one hn]
      exact (Nat.le_ceil _).trans (by simp [n])
    have hn' : (n : ℝ) ≤ ‖h‖ + 2 := by
      dsimp [n]; push_cast; linarith [Nat.ceil_lt_add_one (norm_nonneg h)]
    have hsq : (n : ℝ) ^ 2 ≤ 8 * (1 + ‖h‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ hn.le hn' 2, sq_nonneg (‖h‖ - 1)]
    calc
      F h ≤ ∫⁻ x, ENNReal.ofReal ((n : ℝ) ^ 2) * wt k x ∂ν := by
        apply lintegral_mono; intro x
        have hh := ENNReal.ofReal_le_ofReal (wt_nat_scale n k x)
        simpa [hnk, ENNReal.ofReal_mul (sq_nonneg (n : ℝ))] using hh
      _ = ENNReal.ofReal ((n : ℝ) ^ 2) * F k := lintegral_const_mul _ (wt_meas _)
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) * ENNReal.ofReal |C| := by
        gcongr
        exact (hmass k).trans (ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((hC k hk).trans (le_abs_self C))))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right hsq (abs_nonneg C)]
  let G := stdGaussian (V d)
  have hG : Integrable (fun h : V d ↦ ‖h‖ ^ 2) G :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  have hf : ∫⁻ h, F h ∂G < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono hbound)
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all G fun h ↦ by positivity)).mp
      (((integrable_const 1).add hG).const_mul (8 * |C|)).hasFiniteIntegral
  calc
    _ ≤ ∫⁻ x, 3 * ∫⁻ h, (wt h x : ℝ≥0∞) ∂G ∂ν := by
      apply lintegral_mono; intro x
      change ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ≤
        3 * ∫⁻ h, (wt h x : ℝ≥0∞) ∂stdGaussian (V d)
      rw [gaussian_deficit, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (truncated_le_gaussian (sq_nonneg _))
    _ = 3 * ∫⁻ h, F h ∂G := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_lintegral_swap]
      unfold wt; fun_prop
    _ < ∞ := ENNReal.mul_lt_top (by norm_num) hf

/-! ### Drift and covariance of the remaining exponent -/

private lemma linear_of_jensen {g : V d → ℝ} (hg : Continuous g) (h0 : g 0 = 0)
    (hj : ∀ t h, g (t + h) + g (t - h) = 2 * g t) :
    ∃ l : V d →ₗ[ℝ] ℝ, ∀ t, l t = g t := by
  have hdbl (x) : g (x + x) = 2 * g x := by simpa [h0] using hj x x
  let a : V d →+ ℝ :=
    { toFun := g
      map_zero' := h0
      map_add' := fun x y ↦ by
        have h := hj (x + y) (x - y)
        rw [show x + y + (x - y) = x + x by abel,
          show x + y - (x - y) = y + y by abel, hdbl, hdbl] at h
        linarith }
  exact ⟨(a.toRealLinearMap hg).toLinearMap, fun _ ↦ rfl⟩

private lemma eval_basis (l : V d →ₗ[ℝ] ℝ) (x : V d) : l x = ∑ i, x i * l (basisVec i) := by
  have he : ∑ i, x i • basisVec i = x := by
    ext j
    simp [basisVec, Pi.single_apply, mul_ite]
  conv_lhs => rw [← he]
  simp [map_sum, smul_eq_mul]

private lemma residual_triplet {R : V d → ℂ} (hc : Continuous R) (h0 : R 0 = 0)
    (heven : ∀ t, (R (-t)).re = (R t).re)
    (hk : ∀ h, ∃ k : ℝ, 0 ≤ k ∧ ∀ t, diff₂ R h t = (k : ℂ)) :
    ∃ b : V d, ∃ A : Matrix (Fin d) (Fin d) ℝ, A.PosSemidef ∧ ∀ t,
      R t = (⟪b,t⟫_ℝ : ℂ) * Complex.I - (⟪t,A.toEuclideanLin t⟫_ℝ : ℂ) / 2 := by
  choose k hp hdiff using hk
  have hri (x y) : (R (x + y)).re + (R (x - y)).re = 2 * (R x).re - 2 * k y ∧
      (R (x + y)).im + (R (x - y)).im = 2 * (R x).im := by
    have h := congrArg Complex.re (hdiff y x)
    have hi := congrArg Complex.im (hdiff y x)
    simp [diff₂, Complex.div_ofNat_re, Complex.div_ofNat_im] at h hi
    constructor <;> linarith
  let q (t : V d) := -2 * (R t).re
  have hq0 : q 0 = 0 := by simp [q, h0]
  have hqpos (t) : 0 ≤ q t := by
    have hh := (hri 0 t).1
    simp [h0, heven] at hh
    dsimp [q]; linarith [hp t]
  have hpar (x y) : q (x + y) + q (x - y) = 2 * q x + 2 * q y := by
    have hh := (hri 0 y).1
    simp [h0, heven] at hh
    dsimp [q]; linarith [(hri x y).1]
  have hqc : Continuous q := continuous_const.mul (Complex.continuous_re.comp hc)
  let B (x y : V d) := (q (x + y) - q (x - y)) / 4
  have hsym (x y) : B x y = B y x := by
    have hneg : q (x - y) = q (y - x) := by
      rw [← neg_sub y x]; exact congrArg ((-2 : ℝ) * ·) (heven _)
    simp only [B, add_comm x y, hneg]
  have hB (x : V d) : ∃ l : V d →ₗ[ℝ] ℝ, ∀ t, l t = B x t := by
    apply linear_of_jensen
    · dsimp [B]; fun_prop
    · simp [B]
    · intro t h
      have h₁ := hpar (x + t) h
      have h₂ := hpar (x - t) h
      dsimp [B]
      rw [show x + (t + h) = x + t + h by abel, show x - (t + h) = x - t - h by abel,
        show x + (t - h) = x + t - h by abel, show x - (t - h) = x - t + h by abel]
      linarith
  choose l hl using hB
  have hsum (x y) : B x y = ∑ j, y j * B x (basisVec j) := by
    simpa only [hl] using eval_basis (l x) y
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ B (basisVec i) (basisVec j)
  have hquad (t : V d) : ⟪t,A.toEuclideanLin t⟫_ℝ = q t := by
    have hdiag : B t t = q t := by
      have h := hpar t t
      simp only [sub_self, hq0, add_zero] at h
      simp only [B, sub_self, hq0, sub_zero]; linarith
    rw [← hdiag, hsum, quad_eq_dot]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (t i * ·) ?_
    rw [hsym t, hsum]
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change Aᴴ = A
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      exact hsym (basisVec j) (basisVec i)
    · intro v
      have he := hquad (WithLp.toLp 2 v)
      rw [quad_eq_dot] at he
      simpa only [star_trivial] using he.ge.trans' (hqpos _)
  obtain ⟨L, hL⟩ := linear_of_jensen (Complex.continuous_im.comp hc) (by simp [h0])
    (fun x y ↦ (hri x y).2)
  let b : V d := WithLp.toLp 2 (fun i ↦ L (basisVec i))
  have hb (t : V d) : ⟪b,t⟫_ℝ = (R t).im := by
    change ⟪b,t⟫_ℝ = (Complex.im ∘ R) t
    rw [← hL, eval_basis L]
    simp [b, PiLp.inner_apply]
  refine ⟨b, A, hA, fun t ↦ ?_⟩
  rw [hquad, hb]
  apply Complex.ext <;> simp [q, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private lemma exponent_formula (b : V d) (A : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (V d))
    (t : V d) : exponent b A ν t = Complex.I * (⟪b,t⟫_ℝ : ℂ) - (⟪t,A.toEuclideanLin t⟫_ℝ : ℂ) / 2 +
      ∫ x, (Complex.exp (Complex.I * (⟪t,x⟫_ℝ : ℂ)) - 1 - Set.indicator {y : V d | ‖y‖ ≤ 1}
        (fun y ↦ Complex.I * (⟪t,y⟫_ℝ : ℂ)) x) ∂ν := by
  unfold exponent
  rw [mul_comm Complex.I (⟪b,t⟫_ℝ : ℂ)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1 <;> simp [jump, wave, cut, hx, mul_comm Complex.I]

private lemma triplet_exists {μ : Measure (V d)} [IsProbabilityMeasure μ]
    (hμ : μ.IsInfinitelyDivisible) :
    ∃ b : V d, ∃ A : Matrix (Fin d) (Fin d) ℝ, ∃ ν : Measure (V d),
      A.PosSemidef ∧ ν {0} = 0 ∧ (∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) ∧
      ∀ t, charFun μ t = Complex.exp (exponent b A ν t) := by
  obtain ⟨L,hL,h0,he⟩ := distinguished_log (char_ne_zero hμ)
  choose M hfin hm using root_diff_limit hμ hL h0 he
  obtain ⟨ν, hsf, hn, hν⟩ := glue_law M hm
  have hint := moment_of_tilts hL M hm hν
  let J := exponent 0 0 ν
  let R (t : V d) := L t - J t
  have hJ : Continuous J := exponent_cont _ _ hint
  have hR : Continuous R := hL.sub hJ
  have hR0 : R 0 = 0 := by simp [R,J,exponent,h0,jump,wave]
  have evenL (t : V d) : (L (-t)).re = (L t).re := by
    apply Real.exp_injective
    simp only [← Complex.norm_exp, he, charFun_neg, Complex.norm_conj]
  have evenJ (t : V d) : (J (-t)).re = (J t).re := by
    have hconj (x : V d) : jump (-t) x = (starRingEnd ℂ) (jump t x) := by
      simp [jump, wave, inner_neg_left, ← Complex.exp_conj]
    simp [J, exponent, hconj, integral_conj]
  have hk (h : V d) : ∃ k : ℝ, 0 ≤ k ∧ ∀ t, diff₂ R h t = (k : ℂ) := by
    refine ⟨(M h).real {0}, measureReal_nonneg, fun t ↦ ?_⟩
    have hmass : charFun (M h) t = ((M h).real {0} : ℂ) + charFun (tilt ν h) t := by
      rw [charFun_wave, ← integral_add_compl (measurableSet_singleton (0 : V d)) (wave_int (M h) t),
        integral_singleton, hν, charFun_wave]
      simp [wave, Complex.real_smul]
    have hj := exponent_diff (0 : V d) 0 hint h t
    have hD : diff₂ R h t = diff₂ L h t - diff₂ J h t := by unfold diff₂ R; ring
    rw [hD, ← hm, hmass]
    change _ - diff₂ (exponent 0 0 ν) h t = _
    rw [hj]
    simp
  obtain ⟨b,A,hA,hr⟩ := residual_triplet hR hR0 (fun t ↦ by simp [R, evenL, evenJ]) hk
  refine ⟨b,A,ν,hA,hn,hint,fun t ↦ ?_⟩
  rw [← he]
  apply congrArg Complex.exp
  have hh := hr t
  simp [R, J, exponent] at hh ⊢
  linear_combination hh

private def represents (μ : Measure (V d))
    (p : V d × Matrix (Fin d) (Fin d) ℝ × Measure (V d)) : Prop :=
  p.2.1.PosSemidef ∧ p.2.2 {0} = 0 ∧ (∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂p.2.2 < ∞) ∧
    ∀ t, charFun μ t = Complex.exp (exponent p.1 p.2.1 p.2.2 t)

private theorem representation_and_uniqueness (μ : Measure (V d)) [IsProbabilityMeasure μ] :
    (μ.IsInfinitelyDivisible ↔ ∃ p, represents μ p) ∧
      ∀ p q, represents μ p → represents μ q → p = q := by
  constructor
  · constructor
    · intro hμ
      obtain ⟨b,A,ν,hA,hn,hm,hc⟩ := triplet_exists hμ
      exact ⟨(b,A,ν),hA,hn,hm,hc⟩
    · rintro ⟨⟨b,A,ν⟩,hA,-,hm,hc⟩
      exact id_of_exponent b hA hm hc
  · rintro ⟨b,A,ν⟩ ⟨b',A',ν'⟩ ⟨hA,hn,hm,hc⟩ ⟨hA',hn',hm',hc'⟩
    obtain ⟨rfl,rfl,rfl⟩ := triplet_unique hA hA' hn hn' hm hm' (fun t ↦ (hc t).symm.trans (hc' t))
    rfl

-- The proof also covers dimension zero; the source statement retains its positive-dimension binder.
set_option linter.unusedVariables false in
/-- The multivariate Lévy–Khintchine representation and uniqueness of the generating triplet.
For `d ≥ 1`, a Borel probability measure on Euclidean `ℝᵈ` is infinitely divisible exactly
when it admits the displayed characteristic-function representation. The drift vector,
symmetric positive-semidefinite covariance matrix, and Lévy measure are jointly unique for
the fixed truncation `x * 1_{‖x‖ ≤ 1}`. `Matrix.PosSemidef` includes symmetry over `ℝ`, and
the lower-integral condition expresses finiteness of the Lévy measure's truncated second moment.

Sources: K. Sato, *Lévy Processes and Infinitely Divisible Distributions* (1999), Chapter 2,
Theorem 8.1(i)–(iii), pp. 37–45; J. Bertoin, *Lévy Processes* (1996), Chapter I, Theorem 1. -/
@[nolint unusedArguments]
public theorem isInfinitelyDivisible_iff_levyKhintchine {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    let Represents :
        EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
          Measure (EuclideanSpace ℝ (Fin d)) → Prop := fun triplet ↦
      let b := triplet.1
      let A := triplet.2.1
      let ν := triplet.2.2
      A.PosSemidef ∧ ν {0} = 0 ∧
        (∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          charFun μ ξ = Complex.exp
            (Complex.I * (⟪b, ξ⟫_ℝ : ℂ) - (⟪ξ, A.toEuclideanLin ξ⟫_ℝ : ℂ) / 2 +
              ∫ x, (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) - 1 -
                Set.indicator {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1}
                  (fun y ↦ Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) x) ∂ν)
    (μ.IsInfinitelyDivisible ↔ ∃ triplet, Represents triplet) ∧
      ∀ triplet₁ triplet₂,
        Represents triplet₁ → Represents triplet₂ → triplet₁ = triplet₂ := by
  dsimp only
  simp_rw [← exponent_formula]
  exact representation_and_uniqueness μ

end WantedExt.Probability.MultivariateLevyKhintchine
