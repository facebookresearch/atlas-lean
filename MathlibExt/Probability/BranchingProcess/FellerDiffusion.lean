/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import MathlibExt.Probability.Distributions.Gamma

/-!
# The transition semigroup of Feller's branching diffusion

**Feller's branching diffusion** with diffusion coefficient `b > 0` and growth rate `r` is the
continuous-state branching process (CSBP) with branching mechanism `ψ(u) = b u² - r u`: the
diffusion `dZ = r Z dt + √(2 b Z) dW` on `[0, ∞)`, absorbed at `0`, with generator
`A f(x) = b x f''(x) + r x f'(x)`. Its law at time `t` started from `x` has Laplace transform

`E_x[e^{-u Z_t}] = exp (-x v_t(u))`,   `v_t(u) = u e^{r t} / (1 + b u (e^{r t} - 1) / r)`,

where `v_t(u)` solves `∂_t v = -ψ(v)`, `v_0 = u` (with `(e^{r t} - 1) / r` read as `t` when
`r = 0`). For `t > 0` this is a compound Poisson law: a Poisson number (`poissonMeasure`) of
mean `m_t x`, `m_t = e^{r t} / (b g_t)`, of independent exponential masses of rate
`θ_t = 1 / (b g_t)`, where `g_t = (e^{r t} - 1) / r` (`growth r t`). We take this law as the
definition of the **transition kernel** `transitionKernel b r t x` and prove its Laplace
transform, which determines it.

`HasPointwiseGenerator b r f g` states that the semigroup `P_t f(x) = ∫ f dκ_t(x)` is
differentiable at `t = 0` from the right with derivative `g x` for every `x ≥ 0`: the generator
`A` gives `A f = g` pointwise. Lambert and Schertzer (2020, §2.5) work with the class `𝓔_A` of
the continuous functions `f : [0, ∞) → [0, 1]` with such a `g = A f` continuous and bounded on
`(0, ∞)`, for `b = c / 2` and `r = β = 1`: the CSBP `Z^{(β)}` of their self-similar solutions
(Theorem 2.8).

## Main definitions

* `FellerBranchingDiffusion.growth r t`: `(e^{r t} - 1) / r`, or `t` when `r = 0`.
* `FellerBranchingDiffusion.laplaceExponent b r t u`: `v_t(u)`.
* `FellerBranchingDiffusion.erlang k θ`: the law of a sum of `k` independent exponential
  variables of rate `θ`, on `ℝ≥0`.
* `FellerBranchingDiffusion.transitionKernel b r t x`: the law of `Z_t` started at `x`.
* `FellerBranchingDiffusion.HasPointwiseGenerator b r f g`: `A f = g` pointwise.

## Main results

* `FellerBranchingDiffusion.integral_exp_neg_mul_transitionKernel`: for `t ≥ 0` and `u ≥ 0`,
  `∫ e^{-u y} κ_t(x)(dy) = exp (-x v_t(u))`.
* `FellerBranchingDiffusion.isProbabilityMeasure_transitionKernel`: each `κ_t(x)` is a
  probability measure.
* `FellerBranchingDiffusion.hasPointwiseGenerator_exp_neg_mul`: for `u ≥ 0`,
  `A e^{-u ·}(x) = x ψ(u) e^{-u x}`, the CSBP generator on exponentials.
* `FellerBranchingDiffusion.hasPointwiseGenerator_const`: `A` sends constants to `0`.
* `FellerBranchingDiffusion.hasDerivAt_laplaceExponent_right`,
  `FellerBranchingDiffusion.hasDerivAt_laplaceExponent_left`: the derivatives of `v_t(u)` in `u`
  and in `t`, with `∂ₜ v_t(u) = -ψ(u) ∂ᵤ v_t(u)`.
* `FellerBranchingDiffusion.transitionKernel_singleton_zero`: for `t > 0`,
  `P_x(Z_t = 0) = e^{-m_t x}`.
* `FellerBranchingDiffusion.integral_mul_exp_neg_mul_transitionKernel`: for `t ≥ 0` and `u > 0`,
  `∫ y e^{-u y} κ_t(x)(dy) = x ∂ᵤv_t(u) e^{-x v_t(u)}`.

## References

* W. Feller, *Two singular diffusion problems*, Ann. of Math. 54 (1951), 173–182.
* A. Lambert, *Population dynamics and random genealogies*, Stoch. Models 24 (2008), suppl. 1,
  45–163, §2.2.3.
* A. Lambert and E. Schertzer, *Coagulation-transport equations and the nested coalescents*,
  Probab. Theory Related Fields 176 (2020), 77–147; preprint arXiv:1807.09153, §2.3, §2.5 and
  §2.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Nat

namespace MathlibExt.Probability.FellerBranchingDiffusion

/-- `g_t = (e^{r t} - 1) / r`, read as `t` when `r = 0`: the solution of `g' = r g + 1`,
`g 0 = 0`. -/
noncomputable def growth (r t : ℝ) : ℝ :=
  if r = 0 then t else (exp (r * t) - 1) / r

/-- `g_0 = 0`. -/
@[simp]
theorem growth_zero (r : ℝ) : growth r 0 = 0 := by
  simp [growth]

/-- `g_t > 0` for `t > 0`. -/
theorem growth_pos (r : ℝ) {t : ℝ} (ht : 0 < t) : 0 < growth r t := by
  unfold growth
  split_ifs with hr
  · exact ht
  · rcases lt_or_gt_of_ne hr with h | h
    · exact div_pos_of_neg_of_neg
        (by linarith [exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)]) h
    · exact div_pos (by linarith [one_lt_exp_iff.mpr (mul_pos h ht)]) h

/-- `t ↦ g_t` has derivative `1` at `0`. -/
theorem hasDerivAt_growth_zero (r : ℝ) : HasDerivAt (growth r) 1 0 := by
  unfold growth
  split_ifs with hr
  · exact hasDerivAt_id 0
  · have h := (((hasDerivAt_id (0 : ℝ)).const_mul r).exp.sub_const 1).div_const r
    simp only [mul_zero, exp_zero, id_eq, mul_one, one_mul] at h
    rwa [div_self hr] at h

/-- The **Laplace exponent** `v_t(u) = u e^{r t} / (1 + b u g_t)` of Feller's branching
diffusion: for `b > 0`, `t ≥ 0` and `u ≥ 0`, `E_x[e^{-u Z_t}] = exp (-x v_t(u))`
(`integral_exp_neg_mul_transitionKernel`). -/
noncomputable def laplaceExponent (b r t u : ℝ) : ℝ :=
  u * exp (r * t) / (1 + b * u * growth r t)

/-- `v_0(u) = u`. -/
@[simp]
theorem laplaceExponent_zero (b r u : ℝ) : laplaceExponent b r 0 u = u := by
  simp [laplaceExponent]

/-- `v_t(0) = 0`. -/
@[simp]
theorem laplaceExponent_zero_right (b r t : ℝ) : laplaceExponent b r t 0 = 0 := by
  simp [laplaceExponent]

/-- The **Erlang law** of the sum of `k` independent exponential variables of rate `θ`, meant
for `θ > 0`, on `ℝ≥0`: the gamma law of shape `k` and rate `θ` (read on `ℝ≥0`) for `k ≥ 1`, and
`δ₀` for `k = 0`. -/
noncomputable def erlang (k : ℕ) (θ : ℝ) : Measure ℝ≥0 :=
  if k = 0 then Measure.dirac 0 else (gammaMeasure k θ).map Real.toNNReal

/-- The Laplace transform of the Erlang law: `∫ e^{-u y} erlang k θ (dy) = (θ / (θ + u)) ^ k`
for `θ > 0` and `u ≥ 0`. -/
theorem lintegral_exp_neg_mul_erlang (k : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) :
    ∫⁻ y, ENNReal.ofReal (exp (-(u * y))) ∂(erlang k θ) = ENNReal.ofReal ((θ / (θ + u)) ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [erlang]
  have hk0 : k ≠ 0 := hk.ne'
  have hka : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [erlang, hk0, ↓reduceIte]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hae : (fun z : ℝ => ENNReal.ofReal (exp (-(u * ((Real.toNNReal z : ℝ≥0) : ℝ)))))
      =ᵐ[gammaMeasure k θ] fun z => ENNReal.ofReal (exp ((-u) * z)) := by
    filter_upwards [ae_nonneg_gammaMeasure (k : ℝ) θ] with z hz
    rw [Real.coe_toNNReal z hz, neg_mul]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_mul_gammaMeasure hka hθ (by linarith)) (ae_of_all _ fun z => (exp_pos _).le)]
  congr 1
  have h := mgf_gammaMeasure_of_lt hka hθ (show -u < θ by linarith)
  rw [mgf, sub_neg_eq_add] at h
  simpa [Real.rpow_natCast] using h

/-- The mean number `m_t = e^{r t} / (b g_t)` of exponential masses per unit of initial mass in
the compound Poisson law of `Z_t`, for `b > 0` and `t > 0`. -/
noncomputable def clusterMean (b r t : ℝ) : ℝ :=
  exp (r * t) / (b * growth r t)

/-- The rate `θ_t = 1 / (b g_t)` of the exponential masses in the compound Poisson law of `Z_t`,
for `b > 0` and `t > 0`. -/
noncomputable def clusterRate (b r t : ℝ) : ℝ :=
  1 / (b * growth r t)

/-- The **transition kernel** of Feller's branching diffusion with diffusion coefficient `b`
and growth rate `r` (branching mechanism `ψ(u) = b u² - r u`), meant for `b > 0`: the law of
`Z_t` started at `x`.
For `t > 0` it is the compound Poisson law of a Poisson number (`poissonMeasure`) of mean `m_t x`
of independent exponential masses of rate `θ_t`: the mixture, over the Poisson law of the number
`k` of masses, of the Erlang laws `erlang k θ_t`. For `t ≤ 0` it is `δ_x`. For `b > 0`, `t ≥ 0`
and `u ≥ 0` its Laplace transform is `exp (-x v_t(u))`
(`integral_exp_neg_mul_transitionKernel`), which determines it. -/
noncomputable def transitionKernel (b r t : ℝ) (x : ℝ≥0) : Measure ℝ≥0 :=
  if 0 < t then
    (poissonMeasure (clusterMean b r t * x).toNNReal).bind fun k => erlang k (clusterRate b r t)
  else Measure.dirac x

/-- The series of the compound Poisson Laplace transform:
`∑_k q^k e^{-M} M^k / k! = e^{-M (1 - q)}`. -/
private theorem hasSum_pow_mul_poisson (M q : ℝ) :
    HasSum (fun k : ℕ => q ^ k * (exp (-M) * M ^ k / k !)) (exp (-(M * (1 - q)))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (M * q)).mul_left (exp (-M)) using 1
  · funext k
    rw [mul_pow]
    ring
  · rw [← exp_eq_exp_ℝ, ← exp_add]
    ring_nf

/-- The Laplace transform of the transition kernel, in `ℝ≥0∞`: for `b > 0`, `t > 0` and
`u ≥ 0`, `∫⁻ e^{-u y} κ_t(x)(dy) = exp (-x v_t(u))`. -/
theorem lintegral_exp_neg_mul_transitionKernel {b r t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (x : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ y, ENNReal.ofReal (exp (-(u * y))) ∂(transitionKernel b r t x) =
      ENNReal.ofReal (exp (-(x * laplaceExponent b r t u))) := by
  have hG := growth_pos r ht
  have hbG : 0 < b * growth r t := mul_pos hb hG
  have hθ : 0 < clusterRate b r t := by unfold clusterRate; positivity
  have hM0 : 0 ≤ clusterMean b r t * x := by unfold clusterMean; positivity
  have hq0 : 0 ≤ clusterRate b r t / (clusterRate b r t + u) := by positivity
  have hterm : ∀ k : ℕ,
      (∫⁻ y, ENNReal.ofReal (exp (-(u * y))) ∂(erlang k (clusterRate b r t))) *
          poissonMeasure (clusterMean b r t * x).toNNReal {k} =
        ENNReal.ofReal ((clusterRate b r t / (clusterRate b r t + u)) ^ k *
          (exp (-(clusterMean b r t * x)) * (clusterMean b r t * x) ^ k / k !)) := fun k => by
    rw [lintegral_exp_neg_mul_erlang _ hθ hu, poissonMeasure_singleton, Real.coe_toNNReal _ hM0,
      ← ENNReal.ofReal_mul (by positivity)]
  simp only [transitionKernel, ht, ↓reduceIte]
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable (by fun_prop),
    lintegral_countable']
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (hasSum_pow_mul_poisson _ _).summable, (hasSum_pow_mul_poisson _ _).tsum_eq]
  congr 2
  have h1 : 1 + b * u * growth r t ≠ 0 := by positivity
  have h2 : 1 / (b * growth r t) + u ≠ 0 := by positivity
  unfold laplaceExponent clusterMean clusterRate
  field_simp
  ring

/-- **The Laplace transform of the transition kernel**: for `b > 0`, `t ≥ 0` and `u ≥ 0`,
`∫ e^{-u y} κ_t(x)(dy) = exp (-x v_t(u))`, with `v_t(u) = u e^{r t} / (1 + b u g_t)`. -/
theorem integral_exp_neg_mul_transitionKernel {b r t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (x : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    ∫ y, exp (-(u * y)) ∂(transitionKernel b r t x) = exp (-(x * laplaceExponent b r t u)) := by
  rcases ht.lt_or_eq with ht | rfl
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (exp_pos _).le)
      (by fun_prop), lintegral_exp_neg_mul_transitionKernel hb ht x hu,
      ENNReal.toReal_ofReal (exp_pos _).le]
  · simp [transitionKernel, mul_comm]

/-- For `b > 0`, each `κ_t(x)` is a probability measure. -/
theorem isProbabilityMeasure_transitionKernel {b : ℝ} (hb : 0 < b) (r t : ℝ) (x : ℝ≥0) :
    IsProbabilityMeasure (transitionKernel b r t x) := by
  rcases lt_or_ge 0 t with ht | ht
  · constructor
    have h := lintegral_exp_neg_mul_transitionKernel (r := r) hb ht x le_rfl
    simpa using h
  · simp only [transitionKernel, not_lt.mpr ht, ↓reduceIte]
    infer_instance

/-- The **pointwise generator** of Feller's branching diffusion with diffusion coefficient `b`
and growth rate `r`: `HasPointwiseGenerator b r f g` states that for every `x ≥ 0` the map
`t ↦ P_t f(x) = ∫ f dκ_t(x)` is differentiable at `t = 0` from the right (`t ≥ 0`) with
derivative `g x`, so that the generator `A` gives `A f = g` pointwise. For a bounded measurable
`f`, `P_t f` is the semigroup of the diffusion; for other `f` the integral takes Lean's value `0`
where `f` is not integrable. The class `𝓔_A` of Lambert and Schertzer (2020, §2.5) is that of
the continuous `f : [0, ∞) → [0, 1]` for which such a `g` exists and is continuous and bounded
on `(0, ∞)`. -/
def HasPointwiseGenerator (b r : ℝ) (f g : ℝ≥0 → ℝ) : Prop :=
  ∀ x, HasDerivWithinAt (fun t => ∫ y, f y ∂(transitionKernel b r t x)) (g x) (Ici 0) 0

/-- `t ↦ v_t(u)` has derivative `-ψ(u) = r u - b u²` at `0`. -/
theorem hasDerivAt_laplaceExponent_zero (b r u : ℝ) :
    HasDerivAt (fun t => laplaceExponent b r t u) (r * u - b * u ^ 2) 0 := by
  have hnum : HasDerivAt (fun t => u * exp (r * t)) (u * r) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul r).exp).const_mul u
    simpa using this
  have hden : HasDerivAt (fun t => 1 + b * u * growth r t) (b * u) 0 := by
    have := ((hasDerivAt_growth_zero r).const_mul (b * u)).const_add 1
    simpa using this
  refine (hnum.div hden (by simp)).congr_deriv ?_
  simp
  ring

/-- **The generator on exponentials**: for `b > 0` and `u ≥ 0`, the generator sends
`y ↦ e^{-u y}` to `x ↦ x ψ(u) e^{-u x}` with `ψ(u) = b u² - r u`, the generator of a CSBP with
branching mechanism `ψ` on exponentials. -/
theorem hasPointwiseGenerator_exp_neg_mul {b r : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    HasPointwiseGenerator b r (fun y => exp (-(u * y)))
      fun x => x * (b * u ^ 2 - r * u) * exp (-(u * x)) := by
  intro x
  have hF : HasDerivAt (fun t => exp (-(x * laplaceExponent b r t u)))
      (x * (b * u ^ 2 - r * u) * exp (-(u * x))) 0 := by
    refine (((hasDerivAt_laplaceExponent_zero b r u).const_mul (x : ℝ)).neg).exp.congr_deriv ?_
    simp only [Pi.neg_apply, laplaceExponent_zero]
    rw [mul_comm (x : ℝ) u]
    ring
  refine hF.hasDerivWithinAt.congr (fun t ht => ?_) ?_
  · exact integral_exp_neg_mul_transitionKernel hb ht x hu
  · exact integral_exp_neg_mul_transitionKernel hb le_rfl x hu

/-- For `b > 0`, the semigroup fixes constants, `P_t a = a`, so the generator sends them to
`0`. -/
theorem hasPointwiseGenerator_const {b : ℝ} (hb : 0 < b) (r a : ℝ) :
    HasPointwiseGenerator b r (fun _ => a) fun _ => 0 := by
  intro x
  have h : (fun t => ∫ _, a ∂(transitionKernel b r t x)) = fun _ => a := by
    funext t
    have := isProbabilityMeasure_transitionKernel hb r t x
    simp
  rw [h]
  exact hasDerivWithinAt_const _ _ _

/-! ### Derivatives of the Laplace exponent, extinction and the first moment -/

-- `t ↦ g_t` has derivative `e^{r t}`.
theorem hasDerivAt_growth (r t : ℝ) : HasDerivAt (fun t => growth r t) (exp (r * t)) t := by
  by_cases hr : r = 0
  · subst hr
    have h : (fun t => growth 0 t) = fun t => t := funext fun t => by simp [growth]
    rw [h]
    simpa using hasDerivAt_id' t
  · have h := (((hasDerivAt_id' t).const_mul r).exp.sub_const 1).div_const r
    simp only [growth, hr, ↓reduceIte]
    convert h using 1
    field_simp

-- `r g_t = e^{r t} - 1`.
theorem mul_growth (r t : ℝ) : r * growth r t = exp (r * t) - 1 := by
  by_cases hr : r = 0
  · subst hr
    simp [growth]
  · simp only [growth, hr, ↓reduceIte]
    field_simp

-- `g_t ≥ 0` for `t ≥ 0`.
theorem growth_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ growth r t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact (growth_pos r ht).le

-- `1 + b u g_t > 0` for `b ≥ 0`, `t ≥ 0` and `u ≥ 0`.
theorem one_add_mul_growth_pos {b : ℝ} (hb : 0 ≤ b) (r : ℝ) {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) : 0 < 1 + b * u * growth r t := by
  have := growth_nonneg r ht
  positivity

/-- For every `b`, `r`, `t` and `u` with `1 + b u g_t ≠ 0`, `u ↦ v_t(u)` has derivative
`e^{r t} / (1 + b u g_t)²` at `u`, where `v_t(u) = laplaceExponent b r t u` and
`g_t = growth r t`. -/
theorem hasDerivAt_laplaceExponent_right (b r t u : ℝ) (hD : 1 + b * u * growth r t ≠ 0) :
    HasDerivAt (fun u => laplaceExponent b r t u)
      (exp (r * t) / (1 + b * u * growth r t) ^ 2) u := by
  have hnum : HasDerivAt (fun u => u * exp (r * t)) (1 * exp (r * t)) u :=
    (hasDerivAt_id' u).mul_const (exp (r * t))
  have hden : HasDerivAt (fun u => 1 + b * u * growth r t) (b * 1 * growth r t) u :=
    (((hasDerivAt_id' u).const_mul b).mul_const (growth r t)).const_add 1
  have h := hnum.div hden hD
  unfold laplaceExponent
  convert h using 1
  congr 1
  ring

/-- For every `b`, `r`, `t` and `u` with `1 + b u g_t ≠ 0`, `t ↦ v_t(u)` has derivative
`u e^{r t} (r - b u) / (1 + b u g_t)²` at `t`, where `v_t(u) = laplaceExponent b r t u` and
`g_t = growth r t`: this is `-ψ(u)` times the derivative in `u`
(`hasDerivAt_laplaceExponent_right`), with `ψ(u) = b u² - r u`. -/
theorem hasDerivAt_laplaceExponent_left (b r t u : ℝ) (hD : 1 + b * u * growth r t ≠ 0) :
    HasDerivAt (fun t => laplaceExponent b r t u)
      (u * exp (r * t) * (r - b * u) / (1 + b * u * growth r t) ^ 2) t := by
  have hnum : HasDerivAt (fun t => u * exp (r * t)) (u * (exp (r * t) * (r * 1))) t :=
    ((hasDerivAt_id' t).const_mul r).exp.const_mul u
  have hden : HasDerivAt (fun t => 1 + b * u * growth r t) (b * u * exp (r * t)) t :=
    ((hasDerivAt_growth r t).const_mul (b * u)).const_add 1
  have h := hnum.div hden hD
  unfold laplaceExponent
  convert h using 1
  congr 1
  linear_combination (-(b * u ^ 2) * exp (r * t)) * mul_growth r t

/-- **Extinction probability**: for `b > 0`, `t > 0` and `x ≥ 0`, the kernel charges `0` with mass
`e^{-m_t x}`, where `m_t = clusterMean b r t`: `P_x(Z_t = 0) = e^{-m_t x}`, the probability that the
Poisson number of exponential masses is `0`. -/
theorem transitionKernel_singleton_zero {b r t : ℝ} (hb : 0 < b) (ht : 0 < t) (x : ℝ≥0) :
    transitionKernel b r t x {0} = ENNReal.ofReal (exp (-(clusterMean b r t * x))) := by
  have hM0 : 0 ≤ clusterMean b r t * x := by
    have := growth_pos r ht
    unfold clusterMean
    positivity
  simp only [transitionKernel, ht, ↓reduceIte]
  rw [Measure.bind_apply (measurableSet_singleton 0) (measurable_of_countable _).aemeasurable,
    lintegral_countable', tsum_eq_single 0]
  · simp [erlang, poissonMeasure_singleton, Real.coe_toNNReal _ hM0]
  · intro k hk
    have h : erlang k (clusterRate b r t) {0} = 0 := by
      simp only [erlang, hk, ↓reduceIte]
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
      have hpre : Real.toNNReal ⁻¹' {0} = Set.Iic (0 : ℝ) := by
        ext z
        simp
      rw [hpre, gammaMeasure, withDensity_apply _ measurableSet_Iic,
        ← setLIntegral_congr Iio_ae_eq_Iic]
      exact lintegral_gammaPDF_of_nonpos le_rfl
    simp [h]

private theorem mul_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    y * exp (-(c * y)) ≤ 1 / c := by
  have h := add_one_le_exp (c * y)
  have he : 0 < exp (c * y) := exp_pos _
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he hc]
  nlinarith

/-- **The first moment against `e^{-u y}`**: for `b > 0`, `t ≥ 0`, `x ≥ 0` and `u > 0`,
`∫ y e^{-u y} κ_t(x)(dy) = x ∂ᵤv_t(u) e^{-x v_t(u)}`, with
`∂ᵤv_t(u) = e^{r t} / (1 + b u g_t)²` (`hasDerivAt_laplaceExponent_right`): the derivative in `u`
of `-∫ e^{-u y} κ_t(x)(dy) = -e^{-x v_t(u)}`. -/
theorem integral_mul_exp_neg_mul_transitionKernel {b r t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (x : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    ∫ y, (y : ℝ) * exp (-(u * y)) ∂(transitionKernel b r t x) =
      x * (exp (r * t) / (1 + b * u * growth r t) ^ 2) *
        exp (-(x * laplaceExponent b r t u)) := by
  have hprob := isProbabilityMeasure_transitionKernel hb r t x
  have hD := one_add_mul_growth_pos hb.le r ht hu.le
  have hs : Ioi (u / 2) ∈ 𝓝 u := Ioi_mem_nhds (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := transitionKernel b r t x) (bound := fun _ => 2 / u)
    (F := fun v (y : ℝ≥0) => exp (-(v * y)))
    (F' := fun v (y : ℝ≥0) => -((y : ℝ) * exp (-(v * y)))) hs
    (Eventually.of_forall fun v => (by fun_prop :
      Continuous fun y : ℝ≥0 => exp (-(v * y))).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun y : ℝ≥0 =>
      exp (-(u * y))).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu.le (NNReal.coe_nonneg y)))))
    ((by fun_prop : Continuous fun y : ℝ≥0 =>
      -((y : ℝ) * exp (-(u * y)))).aestronglyMeasurable)
    (ae_of_all _ fun y v hv => by
      have hv : u / 2 < v := hv
      have hy := NNReal.coe_nonneg y
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hy (exp_pos _).le)]
      calc (y : ℝ) * exp (-(v * y)) ≤ y * exp (-(u / 2 * y)) := by
            gcongr
        _ ≤ 1 / (u / 2) := mul_exp_neg_mul_le (by linarith) y
        _ = 2 / u := by field_simp)
    (integrable_const _)
    (ae_of_all _ fun y v _ => by
      have h := ((hasDerivAt_id' v).mul_const (y : ℝ)).neg.exp
      simp only [Pi.neg_apply] at h
      convert h using 1
      ring)
  have hG : HasDerivAt (fun v => exp (-(x * laplaceExponent b r t v)))
      (exp (-(x * laplaceExponent b r t u)) *
        -(x * (exp (r * t) / (1 + b * u * growth r t) ^ 2))) u :=
    (((hasDerivAt_laplaceExponent_right b r t u hD.ne').const_mul (x : ℝ)).neg).exp
  have heq : (fun v => ∫ y, exp (-(v * y)) ∂(transitionKernel b r t x)) =ᶠ[𝓝 u]
      fun v => exp (-(x * laplaceExponent b r t v)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact integral_exp_neg_mul_transitionKernel hb ht x (le_of_lt hv)
  have h := key.2.unique (hG.congr_of_eventuallyEq heq)
  rw [integral_neg] at h
  linear_combination -h

end MathlibExt.Probability.FellerBranchingDiffusion
