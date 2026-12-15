/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckSemigroup
import all MathlibExt.Probability.OrnsteinUhlenbeckSemigroup
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Moments.Basic

/-!
# The Dynkin martingale of the Ornstein–Uhlenbeck process

For an Ornstein–Uhlenbeck process `X` started at `0` with continuous paths and a starting point
`x₀`, the path `ouPath θ x₀ X r = x₀ e^{-θr} + X r` solves `dY = -θ Y dt + σ dW` from `x₀`. This
file proves Dynkin's formula in martingale form: for `f` twice differentiable with `f''` continuous
and `f`, `f'`, `f''` of at most exponential growth,
`f (Y t) - ∫₀ᵗ ouGen θ σ f' f'' (Y r) dr` is a martingale for the natural filtration of `X`
(`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.martingale_dynkin`).

The proof combines the Markov property
(`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.setIntegral_eq_ouSemigroup`) with Dynkin's formula
for the semigroup (`ProbabilityTheory.OrnsteinUhlenbeck.ouSemigroup_sub_eq_integral`), using
Fubini's theorem for the time integral.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

-- An exponential moment bound for `a + X t`, uniform in `t`.
lemma integral_exp_abs_le (hθ : 0 < θ) {X : ℝ≥0 → Ω → ℝ} (hX : IsOrnsteinUhlenbeckFromZero θ σ X P)
    (k : ℝ) (hk : 0 ≤ k) {a : ℝ} (t : ℝ≥0) :
    Integrable (fun ω => exp (k * |a + X t ω|)) P ∧
      ∫ ω, exp (k * |a + X t ω|) ∂P ≤ 2 * exp (k * |a|) * exp (σ ^ 2 / (2 * θ) * k ^ 2 / 2) := by
  have hlaw := hX.hasLaw_eval t
  set v := (σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * t))).toNNReal
  have hint := integrable_exp_abs_add 0 v 1 k a
  simp only [one_mul] at hint
  refine ⟨hlaw.integrable_comp hint, ?_⟩
  have hcomp : ∫ ω, exp (k * |a + X t ω|) ∂P = ∫ x, exp (k * |a + x|) ∂gaussianReal 0 v := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [hcomp]
  have hv : (v : ℝ) ≤ σ ^ 2 / (2 * θ) := by
    simp only [v]
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have : 0 < exp (-2 * θ * t) := exp_pos _
    have : 0 ≤ σ ^ 2 / (2 * θ) := by positivity
    nlinarith
  have hm1 := mgf_gaussianReal (μ := 0) (v := v) (X := id) (p := gaussianReal 0 v) HasLaw.id k
  have hm2 := mgf_gaussianReal (μ := 0) (v := v) (X := id) (p := gaussianReal 0 v) HasLaw.id (-k)
  simp only [mgf, id, zero_mul, zero_add, neg_sq] at hm1 hm2
  calc ∫ x, exp (k * |a + x|) ∂gaussianReal 0 v
      ≤ ∫ x, exp (k * |a|) * (exp (k * x) + exp (-k * x)) ∂gaussianReal 0 v := by
        refine integral_mono hint ((((integrable_exp_mul_gaussianReal k).add
          (integrable_exp_mul_gaussianReal (-k))).const_mul _)) fun x => ?_
        calc exp (k * |a + x|) ≤ exp (k * |a|) * exp (k * |x|) := by
              rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [abs_add_le a x])
          _ ≤ exp (k * |a|) * (exp (k * x) + exp (-k * x)) :=
              mul_le_mul_of_nonneg_left (by
                simpa [abs_mul, abs_of_nonneg hk, neg_mul] using Real.exp_abs_le (k * x))
                (exp_pos _).le
    _ = exp (k * |a|) * (exp (v * k ^ 2 / 2) + exp (v * k ^ 2 / 2)) := by
        rw [integral_const_mul, integral_add (integrable_exp_mul_gaussianReal k)
          (integrable_exp_mul_gaussianReal (-k)), hm1, hm2]
    _ ≤ 2 * exp (k * |a|) * exp (σ ^ 2 / (2 * θ) * k ^ 2 / 2) := by
        have : exp (v * k ^ 2 / 2) ≤ exp (σ ^ 2 / (2 * θ) * k ^ 2 / 2) :=
          exp_le_exp.2 (by nlinarith [sq_nonneg k])
        nlinarith [exp_pos (k * |a|)]

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

/-- **Path from a starting point on real times.** For a process `X` indexed by `ℝ≥0`:
`ouPath θ x₀ X r ω = x₀ e^{-θr} + X r.toNNReal ω`; a negative time `r` is read as time `0` in
`X` (`Real.toNNReal`). When `X` is an Ornstein–Uhlenbeck process started at `0` with rate `θ`,
this is the Ornstein–Uhlenbeck path started at `x₀`.

Source: derived here. -/
noncomputable def ouPath (θ x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  x₀ * exp (-θ * r) + X r.toNNReal ω

lemma ouPath_coe (θ x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouPath θ x₀ X t ω = x₀ * exp (-θ * t) + X t ω := by
  simp [ouPath]

lemma continuous_ouPath (θ x₀ : ℝ) {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => X t ω)
    (ω : Ω) : Continuous fun r => ouPath θ x₀ X r ω := by
  unfold ouPath
  exact (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).add
    ((hcont ω).comp continuous_real_toNNReal)

lemma measurable_ouPath_uncurry (θ x₀ : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, StronglyMeasurable (X t)) (hcont : ∀ ω, Continuous fun t => X t ω)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun p : Ω × ℝ => g (ouPath θ x₀ X p.2 p.1)) := by
  have h : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => g (ouPath θ x₀ X r ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => hg.comp (continuous_ouPath θ x₀ hcont ω))
      (fun r => hg.measurable.comp (measurable_const.add (hm _).measurable))
  have he : (fun p : Ω × ℝ => g (ouPath θ x₀ X p.2 p.1)) =
      (Function.uncurry fun (r : ℝ) (ω : Ω) => g (ouPath θ x₀ X r ω)) ∘ Prod.swap := rfl
  rw [he]
  exact h.comp measurable_swap

lemma abs_ouPath_le (hθ : 0 < θ) (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |x₀ * exp (-θ * r)| ≤ |x₀| := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by nlinarith))

-- Integrability along the path, with a bound uniform in time.
lemma integrable_comp_ouPath (hθ : 0 < θ) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (x₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => g (ouPath θ x₀ X r ω)) P ∧
      ∫ ω, |g (ouPath θ x₀ X r ω)| ∂P ≤
        C * (2 * exp (K * |x₀|) * exp (σ ^ 2 / (2 * θ) * K ^ 2 / 2)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  obtain ⟨hi, hle⟩ := integral_exp_abs_le hθ hX K hK (a := x₀ * exp (-θ * r)) r.toNNReal
  have hint : Integrable (fun ω => g (ouPath θ x₀ X r ω)) P := by
    refine (hi.const_mul C).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hg.measurable.comp_aemeasurable ((hX.isGaussianProcess.aemeasurable _).const_add
        _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hb _
  refine ⟨hint, ?_⟩
  calc ∫ ω, |g (ouPath θ x₀ X r ω)| ∂P ≤
        ∫ ω, C * exp (K * |x₀ * exp (-θ * r) + X r.toNNReal ω|) ∂P :=
        integral_mono hint.abs (hi.const_mul C) fun ω => hb _
    _ = C * ∫ ω, exp (K * |x₀ * exp (-θ * r) + X r.toNNReal ω|) ∂P := integral_const_mul _ _
    _ ≤ C * (2 * exp (K * |x₀ * exp (-θ * r)|) * exp (σ ^ 2 / (2 * θ) * K ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hle hC
    _ ≤ C * (2 * exp (K * |x₀|) * exp (σ ^ 2 / (2 * θ) * K ^ 2 / 2)) := by
        have h1 : exp (K * |x₀ * exp (-θ * r)|) ≤ exp (K * |x₀|) :=
          exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_ouPath_le hθ x₀ hr) hK)
        have := exp_pos (σ ^ 2 / (2 * θ) * K ^ 2 / 2)
        have := exp_pos (K * |x₀ * exp (-θ * r)|)
        refine mul_le_mul_of_nonneg_left ?_ hC
        nlinarith

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

private lemma integrable_prod_of_bound [IsFiniteMeasure P] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {F : Ω × ℝ → ℝ} (hF : Measurable F) {M : ℝ}
    (hint : ∀ᵐ r ∂ν, Integrable (fun ω => F (ω, r)) P)
    (hbd : ∀ᵐ r ∂ν, ∫ ω, |F (ω, r)| ∂P ≤ M) : Integrable F (P.prod ν) := by
  rw [integrable_prod_iff' hF.aestronglyMeasurable]
  refine ⟨hint, (integrable_const M).mono'
    (hF.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_⟩
  filter_upwards [hbd] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using hr

lemma integrable_prod_ouPath (hθ : 0 < θ) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) (x₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) {a b : ℝ} (ha : 0 ≤ a) :
    Integrable (fun p : Ω × ℝ => g (ouPath θ x₀ X p.2 p.1))
      (P.prod (volume.restrict (Ioc a b))) := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine integrable_prod_of_bound (measurable_ouPath_uncurry θ x₀ hm hcont hg)
    (M := C * (2 * exp (K * |x₀|) * exp (σ ^ 2 / (2 * θ) * K ^ 2 / 2))) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (integrable_comp_ouPath hθ hX x₀ hg hK hb (ha.trans hr.1.le)).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (integrable_comp_ouPath hθ hX x₀ hg hK hb (ha.trans hr.1.le)).2

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

lemma abs_ouSemigroup_le (hθ : 0 < θ) {g : ℝ → ℝ} (hg : Continuous g) {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) {h : ℝ} (hh : 0 ≤ h) (z : ℝ) :
    |ouSemigroup θ σ g h z| ≤
      C * exp (K * |z|) * ∫ n, exp (K * √(σ ^ 2 / (2 * θ)) * |n|) ∂gaussianReal 0 1 := by
  unfold ouSemigroup
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (integrable_of_le_exp hg hK hb _ _).abs ((integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal (-_))).const_mul _)
      fun n => ?_)
  refine abs_le_of_le_exp hK hb ?_ ?_
  · rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by nlinarith)
  · rw [abs_of_nonneg (ouStd_nonneg _ _ _)]; exact ouStd_le hθ h

lemma measurable_ouSemigroup_uncurry {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun p : ℝ × ℝ => ouSemigroup θ σ g p.1 p.2) := by
  have hc : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (n : ℝ) =>
      g (exp (-θ * p.1) * p.2 + ouStd θ σ p.1 * n)) := by
    refine Continuous.stronglyMeasurable ?_
    have := continuous_ouStd θ σ
    exact hg.comp (by fun_prop)
  exact (hc.integral_prod_right (ν := gaussianReal 0 1)).measurable

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

-- Adaptedness of the time integral along the path.
lemma stronglyMeasurable_integral_ouPath {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) (x₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ≥0) :
    StronglyMeasurable[Filtration.natural X hm t]
      (fun ω => ∫ r in (0 : ℝ)..t, g (ouPath θ x₀ X r ω)) := by
  set ℱ := Filtration.natural X hm
  set c : ℝ → ℝ := fun r => max 0 (min r t)
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hct : ∀ r, (c r).toNNReal ≤ t := fun r => by
    rw [Real.toNNReal_le_iff_le_coe]; exact max_le (by positivity) (min_le_right _ _)
  have hu : ∀ r, StronglyMeasurable[ℱ t] (fun ω => g (ouPath θ x₀ X (c r) ω)) := fun r => by
    have hX := (Filtration.stronglyAdapted_natural hm (c r).toNNReal).mono (ℱ.mono (hct r))
    exact hg.comp_stronglyMeasurable (stronglyMeasurable_const.add hX)
  have heq : (fun ω => ∫ r in (0 : ℝ)..t, g (ouPath θ x₀ X r ω)) =
      fun ω => ∫ r in Ioc (0 : ℝ) t, g (ouPath θ x₀ X (c r) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [c, min_eq_left hr.2, max_eq_right hr.1.le]
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  have hj : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => g (ouPath θ x₀ X (c r) ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hg.comp (continuous_ouPath θ x₀ hcont ω)).comp hcc) (fun r => (hu r).measurable)
  exact hj.stronglyMeasurable.integral_prod_left

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

lemma integrable_integral_ouPath (hθ : 0 < θ) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) (x₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    Integrable (fun ω => ∫ r in a..b, g (ouPath θ x₀ X r ω)) P := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have h := (integrable_prod_ouPath hθ hX hm hcont x₀ hg hK hb (b := b) ha).integral_prod_left
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [intervalIntegral.integral_of_le hab]

/-- **The Dynkin martingale of the Ornstein–Uhlenbeck process.** Let `X` be an
Ornstein–Uhlenbeck process started at `0` (`IsOrnsteinUhlenbeckFromZero θ σ X P`) with `σ ≠ 0`,
strongly measurable coordinates and continuous paths, and let `x₀` be a starting point. Let `f`
have derivative `f'` and `f'` have derivative `f''` at every point, with `f''` continuous and
`|f x|, |f' x|, |f'' x| ≤ C e^{K|x|}` for all `x`, for some `C` and `0 ≤ K`. Then, along the path
`Y r = ouPath θ x₀ X r`, the process `t ↦ f (Y t) - ∫₀ᵗ ouGen θ σ f' f'' (Y r) dr` is a
martingale for the natural filtration of `X`.

Source: derived here, from `IsOrnsteinUhlenbeckFromZero.setIntegral_eq_ouSemigroup` and
`ouSemigroup_sub_eq_integral`. -/
theorem _root_.ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.martingale_dynkin
    {X : ℝ≥0 → Ω → ℝ} (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hσ : σ ≠ 0)
    (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) (x₀ : ℝ) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''c : Continuous f'') {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |f x| ≤ C * exp (K * |x|))
    (hb' : ∀ x, |f' x| ≤ C * exp (K * |x|)) (hb'' : ∀ x, |f'' x| ≤ C * exp (K * |x|)) :
    Martingale (fun (t : ℝ≥0) ω => f (ouPath θ x₀ X t ω) -
        ∫ r in (0 : ℝ)..t, ouGen θ σ f' f'' (ouPath θ x₀ X r ω)) (Filtration.natural X hm) P := by
  have hθ : 0 < θ := hX.rate_pos
  have := hX.isGaussianProcess.isProbabilityMeasure
  set ℱ := Filtration.natural X hm
  set G := ouGen θ σ f' f''
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hGc : Continuous G := (by unfold ouGen; fun_prop : Continuous (ouGen θ σ f' f''))
  have hGb := abs_ouGen_le (σ := σ) hθ hb' hb''
  have hK1 : (0 : ℝ) ≤ K + 1 := by linarith
  -- adaptedness
  have hadapt : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun ω => f (ouPath θ x₀ X t ω) -
      ∫ r in (0 : ℝ)..t, G (ouPath θ x₀ X r ω)) := fun t => by
    refine StronglyMeasurable.sub ?_ (stronglyMeasurable_integral_ouPath hm hcont x₀ hGc t)
    have hXt := Filtration.stronglyAdapted_natural hm t
    have he : (fun ω => f (ouPath θ x₀ X t ω)) = fun ω => f (x₀ * exp (-θ * t) + X t ω) :=
      funext fun ω => by rw [ouPath_coe]
    rw [he]
    exact hfc.comp_stronglyMeasurable (stronglyMeasurable_const.add hXt)
  have hint : ∀ t : ℝ≥0, Integrable (fun ω => f (ouPath θ x₀ X t ω) -
      ∫ r in (0 : ℝ)..t, G (ouPath θ x₀ X r ω)) P := fun t =>
    (integrable_comp_ouPath hθ hX x₀ hfc hK hb (NNReal.coe_nonneg t)).1.sub
      (integrable_integral_ouPath hθ hX hm hcont x₀ hGc hK1 hGb le_rfl (NNReal.coe_nonneg t))
  refine ⟨hadapt, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    (hadapt s).aestronglyMeasurable).symm
  have hs0 : (0 : ℝ) ≤ s := NNReal.coe_nonneg s
  have hst' : (s : ℝ) ≤ t := hst
  have hAm : MeasurableSet A := ℱ.le s A hA
  set Zs : Ω → ℝ := fun ω => x₀ * exp (-θ * s) + X s ω with hZs_def
  have hZs : Measurable Zs := measurable_const.add (hm s).measurable
  have hcG : ∀ ω, Continuous fun r => G (ouPath θ x₀ X r ω) := fun ω =>
    hGc.comp (continuous_ouPath θ x₀ hcont ω)
  set N := ∫ n, exp ((K + 1) * √(σ ^ 2 / (2 * θ)) * |n|) ∂gaussianReal 0 1
  have hN : 0 ≤ N := integral_nonneg fun _ => (exp_pos _).le
  set C₁ := θ * C + σ ^ 2 / 2 * C
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  have hC₁ : 0 ≤ C₁ := by positivity
  -- integrability of `ω ↦ Q_G(h, Zs ω)` with a uniform bound
  have hQint : ∀ h : ℝ, 0 ≤ h → Integrable (fun ω => ouSemigroup θ σ G h (Zs ω)) P ∧
      ∫ ω, |ouSemigroup θ σ G h (Zs ω)| ∂P ≤
        C₁ * N * (2 * exp ((K + 1) * |x₀ * exp (-θ * s)|) *
          exp (σ ^ 2 / (2 * θ) * (K + 1) ^ 2 / 2)) := fun h hh => by
    obtain ⟨hi, hle⟩ := integral_exp_abs_le hθ hX (K + 1) hK1 (a := x₀ * exp (-θ * s)) s
    have hmeas : Measurable fun ω => ouSemigroup θ σ G h (Zs ω) :=
      (measurable_ouSemigroup hGc h).comp hZs
    have hbd : ∀ ω, |ouSemigroup θ σ G h (Zs ω)| ≤ C₁ * N * exp ((K + 1) * |Zs ω|) := fun ω => by
      have := abs_ouSemigroup_le (σ := σ) hθ hGc hK1 hGb hh (Zs ω)
      calc _ ≤ _ := this
        _ = C₁ * N * exp ((K + 1) * |Zs ω|) := by ring
    have hint' : Integrable (fun ω => ouSemigroup θ σ G h (Zs ω)) P :=
      (hi.const_mul (C₁ * N)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
    refine ⟨hint', ?_⟩
    calc ∫ ω, |ouSemigroup θ σ G h (Zs ω)| ∂P ≤ ∫ ω, C₁ * N * exp ((K + 1) * |Zs ω|) ∂P :=
          integral_mono hint'.abs (hi.const_mul _) hbd
      _ = C₁ * N * ∫ ω, exp ((K + 1) * |Zs ω|) ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg hC₁ hN)
  -- the piece on `[s, t]`
  have : IsFiniteMeasure (volume.restrict (Ioc (s : ℝ) t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hF1 : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) => G (ouPath θ x₀ X r ω))
      ((P.restrict A).prod (volume.restrict (Ioc (s : ℝ) t))) := by
    have h := (integrable_prod_ouPath hθ hX hm hcont x₀ hGc hK1 hGb (b := t) hs0).restrict
      (s := A ×ˢ univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have hF2 : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
      ouSemigroup θ σ G (r - s) (Zs ω))
      ((P.restrict A).prod (volume.restrict (Ioc (s : ℝ) t))) := by
    have hm2 : Measurable (fun p : Ω × ℝ => ouSemigroup θ σ G (p.2 - s) (Zs p.1)) :=
      Measurable.comp (g := fun p : ℝ × ℝ => ouSemigroup θ σ G p.1 p.2)
        (f := fun p : Ω × ℝ => ((p.2 - s : ℝ), Zs p.1)) (measurable_ouSemigroup_uncurry hGc)
        ((measurable_snd.sub_const _).prodMk (hZs.comp measurable_fst))
    refine integrable_prod_of_bound (F := fun p : Ω × ℝ => ouSemigroup θ σ G (p.2 - s) (Zs p.1))
      hm2 (M := C₁ * N * (2 * exp ((K + 1) * |x₀ * exp (-θ * s)|) *
          exp (σ ^ 2 / (2 * θ) * (K + 1) ^ 2 / 2))) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hQint (r - s) (by linarith [hr.1])).1.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (setIntegral_le_integral (hQint (r - s) (by linarith [hr.1])).1.abs
        (Eventually.of_forall fun _ => abs_nonneg _)).trans (hQint (r - s) (by linarith [hr.1])).2
  have hpiece : ∫ ω in A, (∫ r in (s : ℝ)..t, G (ouPath θ x₀ X r ω)) ∂P =
      ∫ ω in A, (∫ u in (0 : ℝ)..(t - s), ouSemigroup θ σ G u (Zs ω)) ∂P := by
    calc ∫ ω in A, (∫ r in (s : ℝ)..t, G (ouPath θ x₀ X r ω)) ∂P
        = ∫ ω in A, (∫ r in Ioc (s : ℝ) t, G (ouPath θ x₀ X r ω)) ∂P := by
          simp only [intervalIntegral.integral_of_le hst']
      _ = ∫ r in Ioc (s : ℝ) t, (∫ ω in A, G (ouPath θ x₀ X r ω) ∂P) :=
          integral_integral_swap hF1
      _ = ∫ r in Ioc (s : ℝ) t, (∫ ω in A, ouSemigroup θ σ G (r - s) (Zs ω) ∂P) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          have hr0 : 0 ≤ r := hs0.trans hr.1.le
          have hsr : s ≤ r.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1.le
          have h := hX.setIntegral_eq_ouSemigroup hm x₀ hGc hK1 hGb hsr hA
          rw [Real.coe_toNNReal _ hr0] at h
          simpa only [ouPath] using h
      _ = ∫ ω in A, (∫ r in Ioc (s : ℝ) t, ouSemigroup θ σ G (r - s) (Zs ω)) ∂P :=
          (integral_integral_swap hF2).symm
      _ = ∫ ω in A, (∫ u in (0 : ℝ)..(t - s), ouSemigroup θ σ G u (Zs ω)) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [← intervalIntegral.integral_of_le hst',
            intervalIntegral.integral_comp_sub_right (fun u => ouSemigroup θ σ G u (Zs ω)),
            sub_self]
  -- the Markov step for `f` and Kolmogorov's identity
  have hMf : ∫ ω in A, f (ouPath θ x₀ X t ω) ∂P =
      ∫ ω in A, ouSemigroup θ σ f (t - s) (Zs ω) ∂P := by
    simp only [ouPath_coe]
    exact hX.setIntegral_eq_ouSemigroup hm x₀ hfc hK hb hst hA
  have hfs : ∀ ω, f (ouPath θ x₀ X s ω) = f (Zs ω) := fun ω => by rw [ouPath_coe]
  have hQf : Integrable (fun ω => ouSemigroup θ σ f (t - s) (Zs ω)) P := by
    have h1 := (integral_exp_abs_le hθ hX K hK (a := x₀ * exp (-θ * s)) s).1
    refine ((h1.const_mul (C * ∫ n, exp (K * √(σ ^ 2 / (2 * θ)) * |n|) ∂gaussianReal 0 1))).mono'
      ((measurable_ouSemigroup hfc _).comp hZs).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_ouSemigroup_le (σ := σ) hθ hfc hK hb (sub_nonneg.2 hst') (Zs ω)).trans (le_of_eq ?_)
    ring
  have hfZ : Integrable (fun ω => f (Zs ω)) P := by
    have := (integrable_comp_ouPath hθ hX x₀ hfc hK hb hs0).1
    simpa only [ouPath_coe] using this
  have hkol : ∫ ω in A, ouSemigroup θ σ f (t - s) (Zs ω) ∂P - ∫ ω in A, f (Zs ω) ∂P =
      ∫ ω in A, (∫ u in (0 : ℝ)..(t - s), ouSemigroup θ σ G u (Zs ω)) ∂P := by
    rw [← integral_sub hQf.integrableOn hfZ.integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact ouSemigroup_sub_eq_integral hθ hσ hf hf' hf''c hK hb hb' hb'' (Zs ω) (sub_nonneg.2 hst')
  have hI0s := integrable_integral_ouPath hθ hX hm hcont x₀ hGc hK1 hGb le_rfl hs0
  have hIst := integrable_integral_ouPath hθ hX hm hcont x₀ hGc hK1 hGb hs0 hst'
  have hfint := fun u : ℝ≥0 => (integrable_comp_ouPath hθ hX x₀ hfc hK hb (NNReal.coe_nonneg u)).1
  simp only [G] at *
  rw [integral_sub (hfint s).integrableOn hI0s.integrableOn,
    integral_sub (hfint t).integrableOn (integrable_integral_ouPath hθ hX hm hcont x₀ hGc hK1
      hGb le_rfl (NNReal.coe_nonneg t)).integrableOn]
  have hsplit : ∀ ω, ∫ r in (0 : ℝ)..t, ouGen θ σ f' f'' (ouPath θ x₀ X r ω) =
      (∫ r in (0 : ℝ)..s, ouGen θ σ f' f'' (ouPath θ x₀ X r ω)) +
        ∫ r in (s : ℝ)..t, ouGen θ σ f' f'' (ouPath θ x₀ X r ω) := fun ω =>
    (intervalIntegral.integral_add_adjacent_intervals ((hcG ω).intervalIntegrable _ _)
      ((hcG ω).intervalIntegrable _ _)).symm
  simp only [hsplit]
  rw [integral_add hI0s.integrableOn hIst.integrableOn, hpiece, hMf]
  simp only [hfs]
  linarith [hkol]

end ProbabilityTheory.OrnsteinUhlenbeck
