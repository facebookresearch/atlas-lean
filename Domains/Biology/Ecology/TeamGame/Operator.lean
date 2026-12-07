/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The selection gradient of the team game as an operator on `L^p[0, 1]`

For `1 ≤ p ≤ ∞`, the selection gradient of the team game, `∇E(f)(x) = ∫₀ˣ f - ∫ₓ¹ f`
(`gradientFun`), is a bounded linear operator on `L^p[0, 1]` (`gradient`), whose values are
continuous functions. The excess `w(f) = ∫₀¹ (x - 1/2) f` of the mean competitive ability is a
bounded linear functional (`mcaFunctional`), and so is the mass `∫₀¹ f` (`massFunctional`). The
projected gradient `A_c f = ∇E(f) - 12 (x - 1/2) ∫₀¹ (y - 1/2) ∇E(f)(y) dy`
(`projectedGradient`) removes the component of the gradient along `x - 1/2`, and the constrained
operator `A f = ∇E(f) - 12 H(w(f)) (x - 1/2) ∫₀¹ (y - 1/2) ∇E(f)(y) dy` (`adaptiveOperator`), with
`H` the Heaviside function, `H(0) = 1`, is `A_c` where `w ≥ 0` and `∇E` where `w < 0`.

## Main definitions

* `gradientFun`, `gradient`: the selection gradient, as a function and as an operator.
* `mcaFunctional`: the excess `w` of the mean competitive ability, as a functional.
* `projectedGradient`, `adaptiveOperator`: the projected gradient `A_c` and the operator `A`.

## Implementation notes

* `H(0) = 1`: the source calls `H` "the indicator function supported on `x ≥ 0`" (§2.4.1). With
  `H(0) = 0`, a constant `c ≠ 0` would have `A c = ∇E(c) = 2 c (x - 1/2) ≠ 0` and would not be
  stationary.
* The identities used by the page theorem
  `Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` are undocumented:
  `mcaFunctional_projectedGradient` (`w(A_c f) = 0`), `massFunctional_gradient` and
  `massFunctional_projectedGradient` (`∫₀¹ ∇E(f) = ∫₀¹ A_c f = -2 w(f)`),
  `integral_mul_gradientFun` (`∫₀¹ f ∇E(f) = E[f, f] = 0`) and `adaptiveOperator_const` (the
  constants are stationary).

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  §2.4, Eq. (9), §2.4.1, §3.1, Eqs. (10) and (16), Lemma 3.1 and the proof of Theorem 3.8.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.TeamGame

/-! ### The measure on `[0, 1]` -/

-- Lebesgue measure on `[0, 1]`.
noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

-- `unitMeasure` is a probability measure.
instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

-- An integral over `[0, 1]` for `unitMeasure` is the interval integral.
theorem integral_unitMeasure (f : ℝ → ℝ) : ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitMeasure, integral_Icc_eq_integral_Ioc]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

-- The extension by `0` outside `[0, 1]`.
noncomputable def extend (f : ℝ → ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f

-- The extension by `0` is integrable exactly when the function is integrable on `[0, 1]`.
theorem integrable_extend_iff {f : ℝ → ℝ} :
    Integrable (extend f) volume ↔ Integrable f unitMeasure :=
  integrable_indicator_iff measurableSet_Icc

-- Elements of `L^p[0, 1]`, `p ≥ 1`, are integrable.
theorem integrable_of_lp (f : Lp ℝ p unitMeasure) : Integrable f unitMeasure :=
  (Lp.memLp f).integrable hp.out

-- The extension by `0` of an element of `L^p[0, 1]` is integrable.
theorem integrable_extend (f : Lp ℝ p unitMeasure) : Integrable (extend f) volume :=
  integrable_extend_iff.2 (integrable_of_lp f)

-- `∫₀¹ |f| ≤ ‖f‖_p`.
theorem integral_abs_le_norm (f : Lp ℝ p unitMeasure) : ∫ x, |f x| ∂unitMeasure ≤ ‖f‖ := by
  have h1 : ∫ x, |f x| ∂unitMeasure = (eLpNorm f 1 unitMeasure).toReal := by
    have h := integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)
    simp only [Real.norm_eq_abs] at h
    rw [eLpNorm_one_eq_lintegral_eNorm, h]
    exact Lp.aestronglyMeasurable f
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hp.out)

-- Interval integrals of `extend f` over subintervals of `[0, 1]` only see `f`.
theorem intervalIntegral_extend {f : ℝ → ℝ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : ∫ x in a..b, extend f x = ∫ x in a..b, f x :=
  intervalIntegral.integral_congr fun x hx => by
    simp only [extend, indicator_of_mem (uIcc_subset_Icc ha hb hx)]

/-! ### The selection gradient -/

/-- **Selection gradient of the team game.** `∇E(f)(x) = ∫₀ˣ f - ∫ₓ¹ f`, with `f` read as `0`
outside `[0, 1]`.

Source: introduced here, for the selection gradient of C.-J. Karlsson, P. Gerlee and J. Rowlett,
"An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025),
24307; numbering of arXiv:2401.17090v1 (the version read), §2.4, Eq. (9), which is stated there
for strategies `f` and `x ∈ [0, 1]`. -/
noncomputable def gradientFun (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, extend f y) - ∫ y in x..1, extend f y

-- `∇E(f)(x) = 2 ∫₀ˣ f - ∫₀¹ f`.
theorem gradientFun_eq {f : ℝ → ℝ} (hf : Integrable (extend f) volume) (x : ℝ) :
    gradientFun f x = 2 * (∫ y in (0 : ℝ)..x, extend f y) - ∫ y in (0 : ℝ)..1, extend f y := by
  rw [gradientFun, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := 1)
    hf.intervalIntegrable hf.intervalIntegrable]
  ring

-- `∇E(f)` is continuous.
theorem continuous_gradientFun {f : ℝ → ℝ} (hf : Integrable (extend f) volume) :
    Continuous (gradientFun f) := by
  rw [funext (gradientFun_eq hf)]
  exact (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) 0)).sub continuous_const

-- `|∇E(f)(x)| ≤ ∫₀¹ |f|` on `[0, 1]`.
theorem abs_gradientFun_le {f : ℝ → ℝ} (hf : Integrable (extend f) volume) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |gradientFun f x| ≤ ∫ y, |f y| ∂unitMeasure := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := extend f) hx.1
  have h2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := extend f) hx.2
  have h3 : (∫ y in (0 : ℝ)..x, |extend f y|) + ∫ y in x..1, |extend f y| =
      ∫ y, |f y| ∂unitMeasure := by
    rw [intervalIntegral.integral_add_adjacent_intervals hf.abs.intervalIntegrable
      hf.abs.intervalIntegrable, integral_unitMeasure]
    exact intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy
      simp only [extend, indicator_of_mem hy]
  rw [gradientFun]
  calc |(∫ y in (0 : ℝ)..x, extend f y) - ∫ y in x..1, extend f y|
      ≤ |∫ y in (0 : ℝ)..x, extend f y| + |∫ y in x..1, extend f y| := abs_sub _ _
    _ ≤ _ := by linarith

-- `∇E(f)` sees `f` only up to null sets of `[0, 1]`.
theorem gradientFun_congr {f g : ℝ → ℝ} (h : f =ᵐ[unitMeasure] g) :
    gradientFun f = gradientFun g := by
  have he : extend f =ᵐ[volume] extend g := by
    have := (ae_restrict_iff' measurableSet_Icc).1 h
    filter_upwards [this] with x hx
    by_cases hx' : x ∈ Icc (0 : ℝ) 1
    · simp only [extend, indicator_of_mem hx', hx hx']
    · simp only [extend, indicator_of_notMem hx']
  funext x
  simp only [gradientFun, intervalIntegral.integral_congr_ae (he.mono fun y hy _ => hy)]

-- `∇E` is additive.
theorem gradientFun_add {f g : ℝ → ℝ} (hf : Integrable (extend f) volume)
    (hg : Integrable (extend g) volume) : gradientFun (f + g) = gradientFun f + gradientFun g := by
  have he : extend (f + g) = extend f + extend g := indicator_add _ _ _
  funext x
  simp only [gradientFun, Pi.add_apply, he]
  rw [intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable]
  ring

-- `∇E` is homogeneous.
theorem gradientFun_smul (c : ℝ) (f : ℝ → ℝ) : gradientFun (c • f) = c • gradientFun f := by
  have he : extend (c • f) = c • extend f := by
    funext y
    by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [extend, hy]
  funext x
  simp only [gradientFun, Pi.smul_apply, he, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

-- `∇E(f)` is in `L^p[0, 1]`.
theorem memLp_gradientFun (f : Lp ℝ p unitMeasure) : MemLp (gradientFun f) p unitMeasure := by
  refine MemLp.of_bound (continuous_gradientFun (integrable_extend f)).aestronglyMeasurable
    (∫ y, |f y| ∂unitMeasure) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs]; exact abs_gradientFun_le (integrable_extend f) hx

/-- **Selection gradient as an operator on `L^p[0, 1]`.** For `1 ≤ p ≤ ∞`, the selection gradient
`f ↦ ∇E(f)` as a bounded linear operator on `L^p[0, 1]`.

Source: introduced here, for the selection gradient of C.-J. Karlsson, P. Gerlee and J. Rowlett,
"An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025),
24307; numbering of arXiv:2401.17090v1 (the version read), §2.4, Eq. (9), which is stated there
as a bounded operator on `L^p[0, 1]` for `1 ≤ p ≤ ∞` (Lemma 3.1). -/
noncomputable def gradient : Lp ℝ p unitMeasure →L[ℝ] Lp ℝ p unitMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_gradientFun f).toLp (gradientFun f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [gradientFun_congr (Lp.coeFn_add f g),
          gradientFun_add (integrable_extend f) (integrable_extend g)]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [gradientFun_congr (Lp.coeFn_smul c f), gradientFun_smul] }
    1 fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp]
      have hbound : ∀ᵐ x ∂unitMeasure, ‖gradientFun f x‖ ≤ ∫ y, |f y| ∂unitMeasure := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs]; exact abs_gradientFun_le (integrable_extend f) hx
      have h1 := eLpNorm_le_of_ae_bound (p := p)
        (continuous_gradientFun (integrable_extend f)).aestronglyMeasurable hbound
      simp only [measure_univ, ENNReal.one_rpow, one_mul] at h1
      calc (eLpNorm (gradientFun f) p unitMeasure).toReal
          ≤ (ENNReal.ofReal (∫ y, |f y| ∂unitMeasure)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = ∫ y, |f y| ∂unitMeasure :=
            ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)
        _ ≤ ‖f‖ := integral_abs_le_norm f

-- `∇E(f)` represents `gradient f`.
theorem coeFn_gradient (f : Lp ℝ p unitMeasure) : gradient f =ᵐ[unitMeasure] gradientFun f :=
  (memLp_gradientFun f).coeFn_toLp

/-! ### Linear functionals -/

-- A bound of a continuous weight on `[0, 1]`.
theorem exists_weight_bound {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ‖φ x‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn

-- A continuous weight times an element of `L^p[0, 1]` is integrable.
theorem integrable_weight_mul {φ : ℝ → ℝ} (hφ : Continuous φ) (h : Lp ℝ p unitMeasure) :
    Integrable (fun x => φ x * h x) unitMeasure :=
  (integrable_of_lp h).bdd_mul hφ.aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall (Classical.choose_spec (exists_weight_bound hφ))))

-- The integral of a continuous weight against an element of `L^p[0, 1]`, as a bounded linear
-- functional.
noncomputable def weightedIntegral (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Lp ℝ p unitMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, φ x * f x ∂unitMeasure
      map_add' := fun f g => by
        rw [← integral_add (integrable_weight_mul hφ f) (integrable_weight_mul hφ g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    (Classical.choose (exists_weight_bound hφ)) fun f => by
      have hC := Classical.choose_spec (exists_weight_bound hφ)
      set C := Classical.choose (exists_weight_bound hφ)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ x, |φ x * f x| ∂unitMeasure ≤ ∫ x, C * |f x| ∂unitMeasure := by
            refine integral_mono_ae (integrable_weight_mul hφ f).abs
              ((integrable_of_lp f).abs.const_mul C) ?_
            rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            exact Eventually.of_forall fun x hx => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x hx)
                (abs_nonneg _)
        _ = C * ∫ x, |f x| ∂unitMeasure := integral_const_mul _ _
        _ ≤ C * ‖f‖ := by
            have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
            exact mul_le_mul_of_nonneg_left (integral_abs_le_norm f) hC0

-- The value of a weighted integral.
theorem weightedIntegral_apply (φ : ℝ → ℝ) (hφ : Continuous φ) (f : Lp ℝ p unitMeasure) :
    weightedIntegral φ hφ f = ∫ x, φ x * f x ∂unitMeasure := rfl

/-- **Excess of the mean competitive ability on `L^p[0, 1]`.** The bounded linear functional
`f ↦ w(f) = ∫₀¹ (x - 1/2) f(x) dx` on `L^p[0, 1]`.

Source: introduced here, for the function `w` of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An
adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307;
numbering of arXiv:2401.17090v1 (the version read), §3.1, Eq. (10), which is stated there for the
functions of `L^p[0, 1]` (§2.4.1). -/
noncomputable def mcaFunctional : Lp ℝ p unitMeasure →L[ℝ] ℝ :=
  weightedIntegral (fun x => x - 1 / 2) (by fun_prop)

-- The mass `∫₀¹ f` as a bounded linear functional on `L^p[0, 1]`.
noncomputable def massFunctional : Lp ℝ p unitMeasure →L[ℝ] ℝ :=
  weightedIntegral (fun _ => 1) continuous_const

-- `mcaFunctional f` is `w` of a representative of `f`.
theorem mcaFunctional_apply (f : Lp ℝ p unitMeasure) :
    mcaFunctional f = mcaExcess f := by
  rw [mcaFunctional, weightedIntegral_apply, integral_unitMeasure, mcaExcess]

-- `massFunctional f` is `∫₀¹ f`.
theorem massFunctional_apply (f : Lp ℝ p unitMeasure) :
    massFunctional f = ∫ x in (0 : ℝ)..1, f x := by
  rw [massFunctional, weightedIntegral_apply, integral_unitMeasure]
  simp


/-! ### The projected gradient and the constrained operator -/

-- `x - 1/2` is in `L^p[0, 1]`.
omit hp in
theorem memLp_centered : MemLp (fun x : ℝ => x - 1 / 2) p unitMeasure := by
  refine MemLp.of_bound (continuous_id.sub continuous_const).aestronglyMeasurable 1 ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]

-- The function `x - 1/2` in `L^p[0, 1]`.
noncomputable def centered : Lp ℝ p unitMeasure := memLp_centered.toLp _

-- The constant function `c` in `L^p[0, 1]`.
noncomputable def constLp (c : ℝ) : Lp ℝ p unitMeasure := (memLp_const c).toLp fun _ => c

-- `centered` is represented by `x - 1/2`.
omit hp in
theorem coeFn_centered : (centered : Lp ℝ p unitMeasure) =ᵐ[unitMeasure] fun x => x - 1 / 2 :=
  memLp_centered.coeFn_toLp

-- `constLp c` is represented by the constant `c`.
omit hp in
theorem coeFn_constLp (c : ℝ) : (constLp c : Lp ℝ p unitMeasure) =ᵐ[unitMeasure] fun _ => c :=
  (memLp_const c).coeFn_toLp

-- The coefficient `∫₀¹ (y - 1/2) ∇E(f)(y) dy` of the projection.
theorem mcaFunctional_gradient (f : Lp ℝ p unitMeasure) :
    mcaFunctional (gradient f) = ∫ x in (0 : ℝ)..1, (x - 1 / 2) * gradientFun f x := by
  rw [mcaFunctional_apply, mcaExcess]
  rw [← integral_unitMeasure, ← integral_unitMeasure]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gradient f] with x hx
  rw [hx]

-- `w(x - 1/2) = ∫₀¹ (x - 1/2)² = 1/12`.
theorem mcaFunctional_centered : mcaFunctional (centered : Lp ℝ p unitMeasure) = 1 / 12 := by
  rw [mcaFunctional_apply, mcaExcess, ← integral_unitMeasure]
  have h : ∫ x, (x - 1 / 2) * (centered : Lp ℝ p unitMeasure) x ∂unitMeasure =
      ∫ x, (x - 1 / 2) * (x - 1 / 2) ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_centered (p := p)] with x hx
    rw [hx]
  rw [h, integral_unitMeasure]
  have hp : (fun x : ℝ => (x - 1 / 2) * (x - 1 / 2)) = fun x => x ^ 2 - x + 1 / 4 := by
    funext x; ring
  have i1 : IntervalIntegrable (fun x : ℝ => x ^ 2 - x) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => x ^ 2 - x).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id'.intervalIntegrable _ _
  rw [hp, intervalIntegral.integral_add i1 intervalIntegrable_const,
    intervalIntegral.integral_sub i2 i3, integral_pow, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

-- `∫₀¹ (x - 1/2) = 0`.
theorem massFunctional_centered : massFunctional (centered : Lp ℝ p unitMeasure) = 0 := by
  rw [massFunctional_apply, ← integral_unitMeasure]
  have h : ∫ x, (centered : Lp ℝ p unitMeasure) x ∂unitMeasure = ∫ x, (x - 1 / 2) ∂unitMeasure :=
    integral_congr_ae (coeFn_centered (p := p))
  rw [h, integral_unitMeasure, intervalIntegral.integral_sub
    (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **Projected selection gradient.** The bounded linear operator
`A_c f = ∇E(f) - 12 (x - 1/2) ∫₀¹ (y - 1/2) ∇E(f)(y) dy` on `L^p[0, 1]`.

Source: introduced here, for the operator `A_c` of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An
adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307;
numbering of arXiv:2401.17090v1 (the version read), proof of Theorem 3.8, which is stated there on
`L^p[0, 1]` for `1 ≤ p ≤ ∞`. -/
noncomputable def projectedGradient : Lp ℝ p unitMeasure →L[ℝ] Lp ℝ p unitMeasure :=
  gradient - (12 : ℝ) • (mcaFunctional.comp gradient).smulRight centered

/-- **Constrained operator of the adaptive dynamics.** The operator
`A f = ∇E(f) - 12 H(w(f)) (x - 1/2) ∫₀¹ (y - 1/2) ∇E(f)(y) dy` on `L^p[0, 1]`, where `H(w) = 1`
for `w ≥ 0` and `H(w) = 0` for `w < 0`.

Source: introduced here, for the constrained selection gradient `A` of C.-J. Karlsson, P. Gerlee
and J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15
(2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §3.1, Eq. (16), which is stated
there with `H` the Heaviside function, "the indicator function supported on `x ≥ 0`" (§2.4.1). -/
noncomputable def adaptiveOperator (f : Lp ℝ p unitMeasure) : Lp ℝ p unitMeasure :=
  if 0 ≤ mcaFunctional f then projectedGradient f else gradient f

-- The projected gradient is the gradient minus its component along `x - 1/2`.
theorem projectedGradient_apply (f : Lp ℝ p unitMeasure) :
    projectedGradient f = gradient f - (12 * mcaFunctional (gradient f)) • centered := by
  simp only [projectedGradient, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_smul]

-- The constraint is preserved by the projected gradient: `w(A_c f) = 0`.
theorem mcaFunctional_projectedGradient (f : Lp ℝ p unitMeasure) :
    mcaFunctional (projectedGradient f) = 0 := by
  rw [projectedGradient_apply, map_sub, map_smul, mcaFunctional_centered, smul_eq_mul]
  ring

-- `∫₀¹ ∇E(f) = -2 w(f)`.
theorem massFunctional_gradient (f : Lp ℝ p unitMeasure) :
    massFunctional (gradient f) = -2 * mcaFunctional f := by
  have he := integrable_extend f
  rw [massFunctional_apply, mcaFunctional_apply, mcaExcess, ← integral_unitMeasure]
  have h1 : ∫ x, (gradient f : Lp ℝ p unitMeasure) x ∂unitMeasure =
      ∫ x in (0 : ℝ)..1, gradientFun f x := by
    rw [← integral_unitMeasure]; exact integral_congr_ae (coeFn_gradient f)
  rw [h1]
  have h2 : ∫ x in (0 : ℝ)..1, gradientFun f x =
      2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, extend f y) - ∫ y in (0 : ℝ)..1, extend f y := by
    have hi : IntervalIntegrable (fun x => 2 * ∫ y in (0 : ℝ)..x, extend f y) volume 0 1 :=
      (continuous_const.mul (intervalIntegral.continuous_primitive
        (fun _ _ => he.intervalIntegrable) 0)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun x _ => gradientFun_eq he x,
      intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    simp
  have hswap := integral_mul_integral_swap (f := fun _ => (1 : ℝ)) intervalIntegrable_const
    he.intervalIntegrable
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hswap
  rw [h2, hswap]
  have h3 : ∀ y ∈ uIcc (0 : ℝ) 1, extend f y * (1 - y) = f y * (1 - y) := fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy; simp only [extend, indicator_of_mem hy]
  have h4 : ∀ y ∈ uIcc (0 : ℝ) 1, extend f y = f y := fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy; simp only [extend, indicator_of_mem hy]
  rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]
  have hf : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact integrable_of_lp f
  have hy : IntervalIntegrable (fun y => y * f y) volume 0 1 :=
    hf.continuousOn_mul (continuousOn_id' _)
  have e1 : ∫ y in (0 : ℝ)..1, f y * (1 - y) =
      (∫ y in (0 : ℝ)..1, f y) - ∫ y in (0 : ℝ)..1, y * f y := by
    rw [← intervalIntegral.integral_sub hf hy]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have e2 : ∫ y in (0 : ℝ)..1, (y - 1 / 2) * f y =
      (∫ y in (0 : ℝ)..1, y * f y) - 1 / 2 * ∫ y in (0 : ℝ)..1, f y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hy (hf.const_mul _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [e1, e2]
  ring

-- `∫₀¹ A_c f = -2 w(f)`.
theorem massFunctional_projectedGradient (f : Lp ℝ p unitMeasure) :
    massFunctional (projectedGradient f) = -2 * mcaFunctional f := by
  rw [projectedGradient_apply, map_sub, map_smul, massFunctional_centered, smul_zero, sub_zero,
    massFunctional_gradient]

-- Antisymmetry of the payoff: `∫₀¹ f ∇E(f) = E[f, f] = 0`.
theorem integral_mul_gradientFun (f : Lp ℝ p unitMeasure) :
    ∫ x, f x * gradientFun f x ∂unitMeasure = 0 := by
  have he := integrable_extend f
  rw [integral_unitMeasure]
  have hf : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact integrable_of_lp f
  set F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, extend f y
  have hFc : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => he.intervalIntegrable) 0
  have h1 : ∫ x in (0 : ℝ)..1, f x * gradientFun f x =
      2 * (∫ x in (0 : ℝ)..1, extend f x * F x) - F 1 * F 1 := by
    have : ∀ x ∈ uIcc (0 : ℝ) 1,
        f x * gradientFun f x = 2 * (extend f x * F x) - F 1 * extend f x := fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        rw [gradientFun_eq he x]; simp only [extend, indicator_of_mem hx, F]; ring
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_sub
      ((he.intervalIntegrable.mul_continuousOn hFc.continuousOn).const_mul 2)
      (he.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hswap := integral_mul_integral_swap he.intervalIntegrable he.intervalIntegrable
  have h2 : ∫ y in (0 : ℝ)..1, extend f y * ∫ x in y..1, extend f x =
      F 1 * F 1 - ∫ y in (0 : ℝ)..1, extend f y * F y := by
    have hsplit : ∀ y, ∫ x in y..1, extend f x = F 1 - F y := fun y => by
      simp only [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := y) (c := 1)
        he.intervalIntegrable he.intervalIntegrable]
      ring
    have : ∀ y, extend f y * (∫ x in y..1, extend f x) = F 1 * extend f y - extend f y * F y :=
      fun y => by rw [hsplit]; ring
    rw [intervalIntegral.integral_congr fun y _ => this y, intervalIntegral.integral_sub
      (he.intervalIntegrable.const_mul _) (he.intervalIntegrable.mul_continuousOn hFc.continuousOn),
      intervalIntegral.integral_const_mul]
  change ∫ x in (0 : ℝ)..1, extend f x * F x = _ at hswap
  rw [h1]
  linarith

-- `∇E(c)(x) = 2 c (x - 1/2)` on `[0, 1]`.
theorem gradientFun_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gradientFun (fun _ => c) x = 2 * c * (x - 1 / 2) := by
  rw [gradientFun, intervalIntegral_extend ⟨le_rfl, zero_le_one⟩ hx,
    intervalIntegral_extend hx ⟨zero_le_one, le_rfl⟩]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

-- `∇E(c) = 2 c (x - 1/2)`.
theorem gradient_constLp (c : ℝ) :
    gradient (constLp c : Lp ℝ p unitMeasure) = (2 * c) • centered := by
  have h : gradientFun (constLp c : Lp ℝ p unitMeasure) = fun x =>
      gradientFun (fun _ => c) x := gradientFun_congr (coeFn_constLp c)
  refine Lp.ext ?_
  filter_upwards [coeFn_gradient (constLp c : Lp ℝ p unitMeasure), Lp.coeFn_smul (2 * c)
    (centered : Lp ℝ p unitMeasure), coeFn_centered (p := p),
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => hx)]
    with x h1 h2 h3 hx
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, congrFun h x, gradientFun_const c hx]

-- Constants have `w = 0`.
theorem mcaFunctional_constLp (c : ℝ) : mcaFunctional (constLp c : Lp ℝ p unitMeasure) = 0 := by
  rw [mcaFunctional_apply, mcaExcess_congr (by
    rw [← unitMeasure]
    exact coeFn_constLp c), mcaExcess_const]

-- The projected gradient vanishes on constants.
theorem projectedGradient_constLp (c : ℝ) :
    projectedGradient (constLp c : Lp ℝ p unitMeasure) = 0 := by
  rw [projectedGradient_apply, gradient_constLp, map_smul, mcaFunctional_centered, smul_eq_mul]
  have : (12 : ℝ) * (2 * c * (1 / 12)) = 2 * c := by ring
  rw [this, sub_self]

-- Constants are stationary.
theorem adaptiveOperator_const (c : ℝ) : adaptiveOperator (constLp c : Lp ℝ p unitMeasure) = 0 := by
  rw [adaptiveOperator, ite_eq_left (mcaFunctional_constLp c).ge, projectedGradient_constLp]

end Domains.Biology.Ecology.TeamGame
