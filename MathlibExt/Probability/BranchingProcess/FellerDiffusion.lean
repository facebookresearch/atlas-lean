/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.Probability.Distributions.Gamma

/-!
# The transition semigroup of Feller's branching diffusion

**Feller's branching diffusion** with diffusion coefficient `b > 0` and growth rate `r` is the
continuous-state branching process (CSBP) with branching mechanism `ψ(u) = b u² - r u`: the
diffusion `dZ = r Z dt + √(2 b Z) dW` on `[0, ∞)`, absorbed at `0`, with generator
`A f(x) = b x f''(x) + r x f'(x)`. Its law at time `t` started from `x` has Laplace transform

`E_x[e^{-u Z_t}] = exp (-x v_t(u))`,   `v_t(u) = u e^{r t} / (1 + b u (e^{r t} - 1) / r)`,

where `v_t(u)` solves `∂_t v = -ψ(v)`, `v_0 = u` (with `(e^{r t} - 1) / r` read as `t` when
`r = 0`). For `t > 0` this is a compound Poisson law: a Poisson number of mean `m_t x`,
`m_t = e^{r t} / (b g_t)`, of independent exponential masses of rate `θ_t = 1 / (b g_t)`, where
`g_t = (e^{r t} - 1) / r` (`growth r t`). We take this law as the definition of the
**transition kernel** `transitionKernel b r t x` and prove its Laplace transform, which
determines it.

Lambert and Schertzer (2020, §2.5) attach to the semigroup `P_t f(x) = ∫ f dκ_t(x)` of a Feller
process the class `𝓔_A` of the continuous functions `f : [0, ∞) → [0, 1]` such that `A f` is a
continuous bounded function on `(0, ∞)` and `t ↦ P_t f(x)` is differentiable at `0` with
derivative `A f(x)` for every `x ≥ 0`; `HasGenerator b r f g` states this for Feller's branching
diffusion, with `g = A f`. They use it with `b = c / 2`, `r = β = 1`, as the CSBP `Z^{(β)}` of
their self-similar solutions (Theorem 2.8).

## Main definitions

* `FellerBranchingDiffusion.growth r t`: `(e^{r t} - 1) / r`, or `t` when `r = 0`.
* `FellerBranchingDiffusion.laplaceExponent b r t u`: `v_t(u)`.
* `FellerBranchingDiffusion.erlang k θ`: the law of a sum of `k` independent exponential
  variables of rate `θ`, on `ℝ≥0`.
* `FellerBranchingDiffusion.transitionKernel b r t x`: the law of `Z_t` started at `x`.
* `FellerBranchingDiffusion.HasGenerator b r f g`: `f ∈ 𝓔_A` and `A f = g`.

## Main results

* `FellerBranchingDiffusion.integral_exp_neg_mul_transitionKernel`: for `t ≥ 0` and `u ≥ 0`,
  `∫ e^{-u y} κ_t(x)(dy) = exp (-x v_t(u))`.
* `FellerBranchingDiffusion.isProbabilityMeasure_transitionKernel`: each `κ_t(x)` is a
  probability measure.
* `FellerBranchingDiffusion.hasGenerator_exp_neg_mul`: `y ↦ e^{-u y}` (`u ≥ 0`) lies in `𝓔_A`,
  with `A e^{-u ·}(x) = x ψ(u) e^{-u x}`, the CSBP generator on exponentials.
* `FellerBranchingDiffusion.hasGenerator_one`: the constant `1` lies in `𝓔_A`, with `A 1 = 0`.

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
diffusion: `E_x[e^{-u Z_t}] = exp (-x v_t(u))`. -/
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

/-- The **Erlang law** of the sum of `k` independent exponential variables of rate `θ`, on
`ℝ≥0`: the gamma law of shape `k` and rate `θ` (read on `ℝ≥0`) for `k ≥ 1`, and `δ₀` for
`k = 0`. -/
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
the compound Poisson law of `Z_t`, `t > 0`. -/
noncomputable def clusterMean (b r t : ℝ) : ℝ :=
  exp (r * t) / (b * growth r t)

/-- The rate `θ_t = 1 / (b g_t)` of the exponential masses in the compound Poisson law of `Z_t`,
`t > 0`. -/
noncomputable def clusterRate (b r t : ℝ) : ℝ :=
  1 / (b * growth r t)

/-- The **transition kernel** of Feller's branching diffusion with diffusion coefficient `b`
and growth rate `r` (branching mechanism `ψ(u) = b u² - r u`): the law of `Z_t` started at `x`.
For `t > 0` it is the compound Poisson law of a Poisson number of mean `m_t x` of independent
exponential masses of rate `θ_t`; for `t ≤ 0` it is `δ_x`. Its Laplace transform is
`exp (-x v_t(u))` (`integral_exp_neg_mul_transitionKernel`), which determines it. -/
noncomputable def transitionKernel (b r t : ℝ) (x : ℝ≥0) : Measure ℝ≥0 :=
  if 0 < t then
    Measure.sum fun k : ℕ =>
      ENNReal.ofReal (exp (-(clusterMean b r t * x)) * (clusterMean b r t * x) ^ k / k !) •
        erlang k (clusterRate b r t)
  else Measure.dirac x

/-- The series of the compound Poisson Laplace transform:
`∑_k e^{-M} M^k / k! q^k = e^{-M (1 - q)}`. -/
private theorem hasSum_poisson_mul_pow (M q : ℝ) :
    HasSum (fun k : ℕ => exp (-M) * M ^ k / k ! * q ^ k) (exp (-(M * (1 - q)))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (M * q)).mul_left (exp (-M)) using 1
  · funext k
    rw [mul_pow]
    ring
  · rw [← exp_eq_exp_ℝ, ← exp_add]
    ring_nf

/-- The Laplace transform of the transition kernel, in `ℝ≥0∞`, for `t > 0`. -/
theorem lintegral_exp_neg_mul_transitionKernel {b r t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (x : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ y, ENNReal.ofReal (exp (-(u * y))) ∂(transitionKernel b r t x) =
      ENNReal.ofReal (exp (-(x * laplaceExponent b r t u))) := by
  have hG := growth_pos r ht
  have hbG : 0 < b * growth r t := mul_pos hb hG
  have hθ : 0 < clusterRate b r t := by unfold clusterRate; positivity
  have hM0 : 0 ≤ clusterMean b r t * x := by unfold clusterMean; positivity
  have hq0 : 0 ≤ clusterRate b r t / (clusterRate b r t + u) := by positivity
  have hterm : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (exp (-(u * y))) ∂(ENNReal.ofReal
        (exp (-(clusterMean b r t * x)) * (clusterMean b r t * x) ^ k / k !) •
          erlang k (clusterRate b r t)) =
      ENNReal.ofReal (exp (-(clusterMean b r t * x)) * (clusterMean b r t * x) ^ k / k ! *
        (clusterRate b r t / (clusterRate b r t + u)) ^ k) := fun k => by
    rw [lintegral_smul_measure, lintegral_exp_neg_mul_erlang _ hθ hu, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity)]
  simp only [transitionKernel, ht, ↓reduceIte, lintegral_sum_measure, hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (hasSum_poisson_mul_pow _ _).summable, (hasSum_poisson_mul_pow _ _).tsum_eq]
  congr 2
  have h1 : 1 + b * u * growth r t ≠ 0 := by positivity
  have h2 : 1 / (b * growth r t) + u ≠ 0 := by positivity
  unfold laplaceExponent clusterMean clusterRate
  field_simp
  ring

/-- **The Laplace transform of the transition kernel**: for `t ≥ 0` and `u ≥ 0`,
`∫ e^{-u y} κ_t(x)(dy) = exp (-x v_t(u))`, with `v_t(u) = u e^{r t} / (1 + b u g_t)`. -/
theorem integral_exp_neg_mul_transitionKernel {b r t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (x : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    ∫ y, exp (-(u * y)) ∂(transitionKernel b r t x) = exp (-(x * laplaceExponent b r t u)) := by
  rcases ht.lt_or_eq with ht | rfl
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (exp_pos _).le)
      (by fun_prop), lintegral_exp_neg_mul_transitionKernel hb ht x hu,
      ENNReal.toReal_ofReal (exp_pos _).le]
  · simp [transitionKernel, mul_comm]

/-- Each `κ_t(x)` is a probability measure. -/
theorem isProbabilityMeasure_transitionKernel {b : ℝ} (hb : 0 < b) (r t : ℝ) (x : ℝ≥0) :
    IsProbabilityMeasure (transitionKernel b r t x) := by
  rcases lt_or_ge 0 t with ht | ht
  · constructor
    have h := lintegral_exp_neg_mul_transitionKernel (r := r) hb ht x le_rfl
    simpa using h
  · simp only [transitionKernel, not_lt.mpr ht, ↓reduceIte]
    infer_instance

/-- **The class `𝓔_A` and the generator `A`** of Feller's branching diffusion with diffusion
coefficient `b` and growth rate `r` (Lambert and Schertzer 2020, §2.5): `HasGenerator b r f g`
states that `f : [0, ∞) → [0, 1]` is continuous, that `g` is continuous and bounded on
`(0, ∞)`, and that for every `x ≥ 0` the map `t ↦ P_t f(x) = ∫ f dκ_t(x)` is differentiable at
`t = 0` (from the right, as `t ≥ 0`) with derivative `g x`. Then `f ∈ 𝓔_A` and `A f = g`. -/
def HasGenerator (b r : ℝ) (f g : ℝ≥0 → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ContinuousOn g (Ioi 0) ∧
    (∃ C, ∀ x, 0 < x → |g x| ≤ C) ∧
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

/-- **The generator on exponentials**: for `u ≥ 0`, `y ↦ e^{-u y}` lies in `𝓔_A` and
`A e^{-u ·}(x) = x ψ(u) e^{-u x}` with `ψ(u) = b u² - r u`, the generator of a CSBP with
branching mechanism `ψ` on exponentials. -/
theorem hasGenerator_exp_neg_mul {b r : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    HasGenerator b r (fun y => exp (-(u * y)))
      fun x => x * (b * u ^ 2 - r * u) * exp (-(u * x)) := by
  refine ⟨by fun_prop, fun y => ⟨(exp_pos _).le, ?_⟩, by fun_prop, ?_, fun x => ?_⟩
  · exact exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ y := y.2; nlinarith)
  · rcases hu.lt_or_eq with hu | rfl
    · refine ⟨|b * u ^ 2 - r * u| / u, fun x _ => ?_⟩
      have hx : (0 : ℝ) ≤ x := x.2
      have hxe : (x : ℝ) * exp (-(u * x)) ≤ 1 / u := by
        have h1 : u * x ≤ exp (u * x) := by linarith [add_one_le_exp (u * (x : ℝ))]
        have h2 : exp (-(u * x)) * exp (u * x) = 1 := by rw [← exp_add]; simp
        rw [le_div_iff₀ hu]
        calc (x : ℝ) * exp (-(u * x)) * u = exp (-(u * x)) * (u * x) := by ring
          _ ≤ exp (-(u * x)) * exp (u * x) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
          _ = 1 := h2
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (exp_pos _), div_eq_mul_one_div]
      calc (x : ℝ) * |b * u ^ 2 - r * u| * exp (-(u * x))
          = |b * u ^ 2 - r * u| * ((x : ℝ) * exp (-(u * x))) := by ring
        _ ≤ |b * u ^ 2 - r * u| * (1 / u) := mul_le_mul_of_nonneg_left hxe (abs_nonneg _)
    · exact ⟨0, fun x _ => by simp⟩
  · have hF : HasDerivAt (fun t => exp (-(x * laplaceExponent b r t u)))
        (x * (b * u ^ 2 - r * u) * exp (-(u * x))) 0 := by
      refine (((hasDerivAt_laplaceExponent_zero b r u).const_mul (x : ℝ)).neg).exp.congr_deriv ?_
      simp only [Pi.neg_apply, laplaceExponent_zero]
      rw [mul_comm (x : ℝ) u]
      ring
    refine hF.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · exact integral_exp_neg_mul_transitionKernel hb ht x hu
    · exact integral_exp_neg_mul_transitionKernel hb le_rfl x hu

/-- The constant function `1` lies in `𝓔_A`, with `A 1 = 0`: `P_t 1 = 1`. -/
theorem hasGenerator_one {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasGenerator b r (fun _ => 1) fun _ => 0 := by
  refine ⟨continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩, continuousOn_const,
    ⟨0, fun _ _ => by simp⟩, fun x => ?_⟩
  have h : (fun t => ∫ _, (1 : ℝ) ∂(transitionKernel b r t x)) = fun _ => 1 := by
    funext t
    have := isProbabilityMeasure_transitionKernel hb r t x
    simp
  rw [h]
  exact hasDerivWithinAt_const _ _ _

end MathlibExt.Probability.FellerBranchingDiffusion
