/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Probability.Statistics.SteinLemma
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Ornstein–Uhlenbeck transition semigroup

For the Ornstein–Uhlenbeck process `dX = -θ X dt + σ dW` started at `0`
(`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero θ σ X P`), this file defines the Gaussian
transition operator, proves Kolmogorov's backward identity for it, and proves the Markov property
of the process in integrated form.

## Main definitions

* `ouStd θ σ h = √(σ² / (2θ) · (1 - e^{-2θh}))`: the standard deviation of the transition over a
  time `h`.
* `ouSemigroup θ σ g h z = ∫ g (e^{-θh} z + ouStd θ σ h · n) dN(0, 1)(n)`.
* `ouGen θ σ f' f'' x = -θ x f'(x) + σ² / 2 · f''(x)`: the generator, from given derivatives.

## Main results

* `ouSemigroup_sub_eq_integral`: for `f` twice differentiable with `f''` continuous and
  `f`, `f'`, `f''` of at most exponential growth,
  `ouSemigroup θ σ f h z - f z = ∫₀ʰ ouSemigroup θ σ (ouGen θ σ f' f'') r z dr`.
* `ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.setIntegral_eq_ouSemigroup`: for `s ≤ t` and an
  event `A` of the natural filtration at time `s`,
  `∫_A g (x₀ e^{-θt} + X t) = ∫_A ouSemigroup θ σ g (t - s) (x₀ e^{-θs} + X s)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory.OrnsteinUhlenbeck

-- integrability of exponential-growth functions along an affine map under N(0,1)
lemma exp_mul_abs_le_add (c x : ℝ) : exp (c * |x|) ≤ exp (c * x) + exp (-c * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, show c * -x = -c * x by ring]; linarith [exp_pos (c * x)]

lemma integrable_exp_mul_abs (c : ℝ) :
    Integrable (fun n : ℝ => exp (c * |n|)) (gaussianReal 0 1) :=
  ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_mul_abs_le_add c n)

lemma integrable_of_le_exp {g : ℝ → ℝ} (hg : Continuous g) {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) (a b : ℝ) :
    Integrable (fun n => g (a + b * n)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs (K * |b|)).const_mul (C * exp (K * |a|))).mono'
    (by fun_prop) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs]
  refine (hb _).trans ?_
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  have : exp (K * |a + b * n|) ≤ exp (K * |a|) * exp (K * |b| * |n|) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := abs_add_le a (b * n)
    rw [abs_mul] at this
    nlinarith
  calc C * exp (K * |a + b * n|) ≤ C * (exp (K * |a|) * exp (K * |b| * |n|)) :=
        mul_le_mul_of_nonneg_left this hC
    _ = C * exp (K * |a|) * exp (K * |b| * |n|) := by ring

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

/-- **Standard deviation of the Ornstein–Uhlenbeck transition.** For the Ornstein–Uhlenbeck
process `dX = -θ X dt + σ dW` and a time `h`: `ouStd θ σ h = √(σ² / (2θ) · (1 - e^{-2θh}))`,
with `Real.sqrt` (which is `0` on negative numbers).

Source: derived here. -/
noncomputable def ouStd (θ σ h : ℝ) : ℝ := √(σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h)))

/-- **Ornstein–Uhlenbeck transition operator.** Over a time `h`:
`ouSemigroup θ σ g h z = ∫ g (e^{-θh} z + ouStd θ σ h · n) dN(0, 1)(n)`, a Bochner integral
against the standard Gaussian (`0` when the integrand is not integrable).

Source: derived here. -/
noncomputable def ouSemigroup (θ σ : ℝ) (g : ℝ → ℝ) (h z : ℝ) : ℝ :=
  ∫ n, g (exp (-θ * h) * z + ouStd θ σ h * n) ∂gaussianReal 0 1

variable {θ σ : ℝ}

lemma continuous_ouStd (θ σ : ℝ) : Continuous (ouStd θ σ) := by
  unfold ouStd; fun_prop

lemma ouStd_zero (θ σ : ℝ) : ouStd θ σ 0 = 0 := by simp [ouStd]

lemma ouStd_le (hθ : 0 < θ) (h : ℝ) : ouStd θ σ h ≤ √(σ ^ 2 / (2 * θ)) := by
  unfold ouStd
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ σ ^ 2 / (2 * θ) := by positivity
  have h1 : 0 < exp (-2 * θ * h) := exp_pos _
  nlinarith

lemma ouStd_nonneg (θ σ h : ℝ) : 0 ≤ ouStd θ σ h := Real.sqrt_nonneg _

lemma ouStd_sq (hθ : 0 < θ) {h : ℝ} (hh : 0 ≤ h) :
    ouStd θ σ h ^ 2 = σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h)) := by
  unfold ouStd
  rw [Real.sq_sqrt]
  have : 0 ≤ σ ^ 2 / (2 * θ) := by positivity
  have : exp (-2 * θ * h) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  nlinarith

lemma ouStd_pos (hθ : 0 < θ) (hσ : σ ≠ 0) {h : ℝ} (hh : 0 < h) : 0 < ouStd θ σ h := by
  unfold ouStd
  refine Real.sqrt_pos.2 (mul_pos (by positivity) ?_)
  have : exp (-2 * θ * h) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  linarith

lemma ouStd_mono (hθ : 0 < θ) {h₁ h₂ : ℝ} (h : h₁ ≤ h₂) : ouStd θ σ h₁ ≤ ouStd θ σ h₂ := by
  unfold ouStd
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : exp (-2 * θ * h₂) ≤ exp (-2 * θ * h₁) := exp_le_exp.2 (by nlinarith)
  linarith

lemma hasDerivAt_ouStd (hθ : 0 < θ) (hσ : σ ≠ 0) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (ouStd θ σ) (σ ^ 2 * exp (-2 * θ * h) / (2 * ouStd θ σ h)) h := by
  have hv : HasDerivAt (fun h => σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h)))
      (σ ^ 2 * exp (-2 * θ * h)) h := by
    have := (((hasDerivAt_id h).const_mul (-2 * θ)).exp.const_sub 1).const_mul (σ ^ 2 / (2 * θ))
    simp only [id] at this
    convert this using 1
    field_simp
  have hne : σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h)) ≠ 0 := by
    have := ouStd_pos hθ hσ hh
    unfold ouStd at this
    exact (Real.sqrt_pos.1 this).ne'
  exact hv.sqrt hne

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {θ σ : ℝ}

lemma abs_le_of_le_exp {g : ℝ → ℝ} {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |g x| ≤ C * exp (K * |x|))
    {a b B z n : ℝ} (ha : |a| ≤ 1) (hbB : |b| ≤ B) :
    |g (a * z + b * n)| ≤ C * exp (K * |z|) * exp (K * B * |n|) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  refine (hb _).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have h1 : |a * z + b * n| ≤ |z| + B * |n| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := abs_nonneg z; have := abs_nonneg n
    nlinarith
  nlinarith

lemma continuousOn_ouSemigroup (hθ : 0 < θ) {g : ℝ → ℝ} (hg : Continuous g) {C K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) (z : ℝ) :
    ContinuousOn (fun h => ouSemigroup θ σ g h z) (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun n => C * exp (K * |z|) *
    exp (K * √(σ ^ 2 / (2 * θ)) * |n|)) (fun h _ => by unfold ouStd; fun_prop) (fun h hh => ?_)
    ((integrable_exp_mul_abs _).const_mul _) (Eventually.of_forall fun n => ?_)
  · refine Eventually.of_forall fun n => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_le_exp hK hb ?_ ?_
    · rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by nlinarith [mem_Ici.1 hh])
    · rw [abs_of_nonneg (ouStd_nonneg _ _ _)]; exact ouStd_le hθ h
  · exact (hg.comp ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const |>.add ((continuous_ouStd θ σ).mul continuous_const))).continuousOn

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {θ σ : ℝ}

/-- **Ornstein–Uhlenbeck generator from given derivatives.**
`ouGen θ σ f' f'' x = -θ x f'(x) + σ² / 2 · f''(x)`. The theorems that use it take `f'` and
`f''` to be the derivatives of a function `f`.

Source: derived here. -/
noncomputable def ouGen (θ σ : ℝ) (f' f'' : ℝ → ℝ) (x : ℝ) : ℝ := -θ * x * f' x + σ ^ 2 / 2 * f'' x

lemma abs_le_exp_abs (x : ℝ) : |x| ≤ exp |x| := by
  have := add_one_le_exp |x|; linarith

lemma hasDerivAt_ouSemigroup (hθ : 0 < θ) (hσ : σ ≠ 0) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''c : Continuous f'') {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |f x| ≤ C * exp (K * |x|))
    (hb' : ∀ x, |f' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x, |f'' x| ≤ C * exp (K * |x|)) (z : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun h => ouSemigroup θ σ f h z) (ouSemigroup θ σ (ouGen θ σ f' f'') r z) r := by
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set a : ℝ → ℝ := fun h => exp (-θ * h)
  set b : ℝ → ℝ := ouStd θ σ
  set a' : ℝ → ℝ := fun h => -θ * exp (-θ * h)
  set b' : ℝ → ℝ := fun h => σ ^ 2 * exp (-2 * θ * h) / (2 * ouStd θ σ h)
  have hb0 : 0 < b (r / 2) := ouStd_pos hθ hσ (by linarith)
  set B := √(σ ^ 2 / (2 * θ))
  set B' := σ ^ 2 / (2 * b (r / 2))
  have hs : Ioo (r / 2) (2 * r) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hda : ∀ ρ, HasDerivAt a (a' ρ) ρ := fun ρ => by
    have := ((hasDerivAt_id ρ).const_mul (-θ)).exp
    simpa [a, a', mul_comm] using this
  have hdiff : ∀ n, ∀ ρ ∈ Ioo (r / 2) (2 * r), HasDerivAt (fun h => f (a h * z + b h * n))
      (f' (a ρ * z + b ρ * n) * (a' ρ * z + b' ρ * n)) ρ := by
    intro n ρ hρ
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    exact (hf _).comp ρ (((hda ρ).mul_const z).add ((hasDerivAt_ouStd hθ hσ hρ0).mul_const n))
  have hbound : ∀ n, ∀ ρ ∈ Ioo (r / 2) (2 * r),
      ‖f' (a ρ * z + b ρ * n) * (a' ρ * z + b' ρ * n)‖ ≤
        C * exp (K * |z|) * (θ * |z| + B') * exp ((K * B + 1) * |n|) := by
    intro n ρ hρ
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    have ha1 : |a ρ| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by nlinarith)
    have hbB : |b ρ| ≤ B := by rw [abs_of_nonneg (ouStd_nonneg _ _ _)]; exact ouStd_le hθ ρ
    have hbρ : b (r / 2) ≤ b ρ := ouStd_mono hθ hρ.1.le
    have ha' : |a' ρ| ≤ θ := by
      simp only [a', abs_mul, abs_neg, abs_of_pos hθ, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right hθ.le (exp_le_one_iff.2 (by nlinarith))
    have hbd' : |b' ρ| ≤ B' := by
      have hpos : 0 < 2 * ouStd θ σ ρ := by linarith [ouStd_pos hθ hσ hρ0]
      simp only [b', B']
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * exp (-2 * θ * ρ)),
        abs_of_pos hpos]
      have he : exp (-2 * θ * ρ) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      calc σ ^ 2 * exp (-2 * θ * ρ) / (2 * ouStd θ σ ρ) ≤ σ ^ 2 / (2 * ouStd θ σ ρ) :=
            div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg σ) he) hpos.le
        _ ≤ σ ^ 2 / (2 * b (r / 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg σ) (by linarith) (by linarith)
    have h1 := abs_le_of_le_exp hK hb' (z := z) (n := n) ha1 hbB
    have h2 : |a' ρ * z + b' ρ * n| ≤ (θ * |z| + B') * exp |n| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (a' ρ) z, abs_mul (b' ρ) n]
      have h1n : 1 ≤ exp |n| := one_le_exp (abs_nonneg n)
      have hB' : 0 ≤ B' := by positivity
      have h3 : |a' ρ| * |z| ≤ θ * |z| := mul_le_mul_of_nonneg_right ha' (abs_nonneg z)
      have h4 : |b' ρ| * |n| ≤ B' * exp |n| := mul_le_mul hbd' (abs_le_exp_abs n) (abs_nonneg n) hB'
      have h5 : θ * |z| ≤ θ * |z| * exp |n| :=
        le_mul_of_one_le_right (mul_nonneg hθ.le (abs_nonneg z)) h1n
      nlinarith
    rw [Real.norm_eq_abs, abs_mul]
    have hexp : exp ((K * B + 1) * |n|) = exp (K * B * |n|) * exp |n| := by
      rw [← exp_add]; ring_nf
    rw [hexp]
    have := abs_nonneg (f' (a ρ * z + b ρ * n))
    calc |f' (a ρ * z + b ρ * n)| * |a' ρ * z + b' ρ * n|
        ≤ (C * exp (K * |z|) * exp (K * B * |n|)) * ((θ * |z| + B') * exp |n|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      _ = C * exp (K * |z|) * (θ * |z| + B') * (exp (K * B * |n|) * exp |n|) := by ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun h n => f (a h * z + b h * n))
    (F' := fun h n => f' (a h * z + b h * n) * (a' h * z + b' h * n)) (x₀ := r)
    (bound := fun n => C * exp (K * |z|) * (θ * |z| + B') * exp ((K * B + 1) * |n|)) hs
    (Eventually.of_forall fun h =>
      (hfc.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrable_of_le_exp hfc hK hb _ _)
    ((hf'c.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun n ρ hρ => hbound n ρ hρ)
    ((integrable_exp_mul_abs _).const_mul _)
    (Eventually.of_forall fun n ρ hρ => hdiff n ρ hρ)
  refine key.2.congr_deriv ?_
  symm
  have hI1 : Integrable (fun n => f' (a r * z + b r * n)) (gaussianReal 0 1) :=
    integrable_of_le_exp hf'c hK hb' _ _
  have hI2 : Integrable (fun n => f'' (a r * z + b r * n)) (gaussianReal 0 1) :=
    integrable_of_le_exp hf''c hK hb'' _ _
  obtain ⟨hI3, hS⟩ := integrable_and_integral_sub_mul_gaussianReal 0 1
    (g := fun n => f' (a r * z + b r * n)) (g' := fun n => b r * f'' (a r * z + b r * n))
    (fun n => by
      have h1 : HasDerivAt (fun n => a r * z + b r * n) (b r) n := by
        simpa using ((hasDerivAt_id n).const_mul (b r)).const_add (a r * z)
      exact ((hf' (a r * z + b r * n)).comp n h1).congr_deriv (mul_comm _ _)) (hI2.const_mul _)
  simp only [sub_zero, NNReal.coe_one, one_mul] at hI3 hS
  rw [integral_const_mul] at hS
  have hbr : b r ≠ 0 := (ouStd_pos hθ hσ hr).ne'
  have hsq := ouStd_sq (σ := σ) hθ hr.le
  have hlhs : ouSemigroup θ σ (ouGen θ σ f' f'') r z =
      ∫ n, ((-θ * a r * z) * f' (a r * z + b r * n) + (-θ * b r) * (n * f' (a r * z + b r * n)) +
        σ ^ 2 / 2 * f'' (a r * z + b r * n)) ∂gaussianReal 0 1 := by
    unfold ouSemigroup ouGen
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [a, b]
    ring
  rw [integral_add ((hI1.const_mul _).fun_add (hI3.const_mul _)) (hI2.const_mul _),
    integral_add (hI1.const_mul _) (hI3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hlhs
  have hrhs : (∫ n, f' (a r * z + b r * n) * (a' r * z + b' r * n) ∂gaussianReal 0 1) =
      ∫ n, ((a' r * z) * f' (a r * z + b r * n) + b' r * (n * f' (a r * z + b r * n)))
        ∂gaussianReal 0 1 := by
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    ring
  rw [integral_add (hI1.const_mul _) (hI3.const_mul _), integral_const_mul,
    integral_const_mul] at hrhs
  rw [hlhs, hrhs, hS]
  have hb'b : b' r * b r = σ ^ 2 * exp (-2 * θ * r) / 2 := by
    have hbr' : ouStd θ σ r ≠ 0 := hbr
    simp only [b', b]
    field_simp
  have hθb : θ * b r ^ 2 = σ ^ 2 / 2 * (1 - exp (-2 * θ * r)) := by
    simp only [b]; rw [hsq]; field_simp
  simp only [a', a]
  linear_combination (-(∫ n, f'' (exp (-θ * r) * z + b r * n) ∂gaussianReal 0 1)) * hθb +
    (-(∫ n, f'' (exp (-θ * r) * z + b r * n) ∂gaussianReal 0 1)) * hb'b

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {θ σ : ℝ}

lemma ouSemigroup_zero (g : ℝ → ℝ) (z : ℝ) : ouSemigroup θ σ g 0 z = g z := by
  simp [ouSemigroup, ouStd_zero]

lemma abs_ouGen_le (hθ : 0 < θ) {f' f'' : ℝ → ℝ} {C K : ℝ}
    (hb' : ∀ x, |f' x| ≤ C * exp (K * |x|)) (hb'' : ∀ x, |f'' x| ≤ C * exp (K * |x|)) (x : ℝ) :
    |ouGen θ σ f' f'' x| ≤ (θ * C + σ ^ 2 / 2 * C) * exp ((K + 1) * |x|) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb' 0).trans (by simp))
  have he : exp ((K + 1) * |x|) = exp (K * |x|) * exp |x| := by rw [← exp_add]; ring_nf
  have h1 : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
  have h2 := abs_le_exp_abs x
  unfold ouGen
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hθ, he,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)]
  have e1 := hb' x; have e2 := hb'' x
  have hex : 0 ≤ C * exp (K * |x|) := by positivity
  have := abs_nonneg x
  nlinarith [mul_le_mul e1 h2 (abs_nonneg x) hex, mul_le_mul e2 h1 zero_le_one hex,
    mul_nonneg hθ.le (mul_nonneg hex (exp_pos |x|).le)]

/-- **Kolmogorov's backward identity for the Ornstein–Uhlenbeck semigroup.** Let `0 < θ`,
`σ ≠ 0`, and let `f` have derivative `f'` and `f'` have derivative `f''` at every point, with `f''`
continuous and `|f x|, |f' x|, |f'' x| ≤ C e^{K|x|}` for all `x`, for some `C` and `0 ≤ K`. Then
for `0 ≤ h` and every `z`,
`ouSemigroup θ σ f h z - f z = ∫₀ʰ ouSemigroup θ σ (ouGen θ σ f' f'') r z dr`.

Source: derived here: the time derivative of the Gaussian integral is taken under the integral
sign, and Stein's lemma turns its noise term into the second-derivative term. -/
theorem ouSemigroup_sub_eq_integral (hθ : 0 < θ) (hσ : σ ≠ 0) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''c : Continuous f'') {C K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |f x| ≤ C * exp (K * |x|))
    (hb' : ∀ x, |f' x| ≤ C * exp (K * |x|)) (hb'' : ∀ x, |f'' x| ≤ C * exp (K * |x|))
    (z : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ouSemigroup θ σ f h z - f z = ∫ r in (0 : ℝ)..h, ouSemigroup θ σ (ouGen θ σ f' f'') r z := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hGc : Continuous (ouGen θ σ f' f'') := by unfold ouGen; fun_prop
  have hGcont := continuousOn_ouSemigroup (σ := σ) hθ hGc (by linarith)
    (abs_ouGen_le hθ hb' hb'') z
  have hQcont := continuousOn_ouSemigroup (σ := σ) hθ hfc hK hb z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh (hQcont.mono Icc_subset_Ici_self)
    (fun r hr => hasDerivAt_ouSemigroup hθ hσ hf hf' hf''c hK hb hb' hb'' z hr.1)
    ((hGcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hh), ouSemigroup_zero]

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- The increment `X t - c X s` is independent of the path up to `s` when the covariances factor;
-- the argument is that of `IsGaussianProcess.condExp_natural_eq_of_covariance`.
theorem indepFun_sub_path {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) {s t : ℝ≥0} (c : ℝ)
    (hc : ∀ u ≤ s, cov[X u, X t; P] = c * cov[X u, X s; P]) :
    IndepFun (fun ω => X t ω - c * X s ω) (fun ω (u : Set.Iic s) => X u ω) P := by
  have := hX.isProbabilityMeasure
  have hs := (hX.hasGaussianLaw_eval s).memLp_two
  have ht := (hX.hasGaussianLaw_eval t).memLp_two
  have hcs : MemLp (fun ω ↦ c * X s ω) 2 P := hs.const_mul c
  let R : Ω → ℝ := fun ω ↦ X t ω - c * X s ω
  let Y : Ω → Set.Iic s → ℝ := fun ω u ↦ X u ω
  have hjoint : IsGaussianProcess
      (Sum.elim (fun _ : Unit ↦ R) (fun u : Set.Iic s ↦ X u)) P := by
    apply hX.of_isGaussianProcess
    rintro (u | ⟨u, hu⟩)
    · exact ⟨{s, t},
        { toFun x := x ⟨t, by simp⟩ - c * x ⟨s, by simp⟩
          map_add' x y := by simp; ring
          map_smul' a x := by simp; ring }, by simp [R]⟩
    · exact ⟨{u},
        { toFun x := x ⟨u, by simp⟩
          map_add' x y := by simp
          map_smul' a x := by simp }, by simp⟩
  have hindpath : IndepFun (fun ω (_ : Unit) ↦ R ω) Y P := by
    apply hjoint.indepFun_of_covariance_eq_zero
    · intro u
      exact (hX.hasGaussianLaw_eval t).aemeasurable.sub
        ((hX.hasGaussianLaw_eval s).aemeasurable.const_mul c)
    · intro u
      exact (hX.hasGaussianLaw_eval u).aemeasurable
    · intro v u
      change cov[fun ω ↦ X t ω - c * X s ω, X u; P] = 0
      rw [covariance_fun_sub_left ht hcs (hX.hasGaussianLaw_eval u).memLp_two,
        covariance_const_mul_left, covariance_comm (X := X t),
        covariance_comm (X := X s), hc u u.property]
      ring
  exact hindpath.comp (measurable_pi_apply ()) measurable_id

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

lemma integrable_exp_mul_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℝ => exp (c * |n|)) (gaussianReal μ v) :=
  ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_mul_abs_le_add c n)

-- The integral of a function of an independent pair, as an iterated integral.
private lemma integral_comp_of_indepFun {β : Type*} [MeasurableSpace β] [IsProbabilityMeasure P]
    {Y : Ω → β} {R : Ω → ℝ} (hY : Measurable Y) (hR : Measurable R) (hind : IndepFun Y R P)
    {Φ : β × ℝ → ℝ} (hΦ : Measurable Φ) (hint : Integrable Φ ((P.map Y).prod (P.map R))) :
    ∫ ω, Φ (Y ω, R ω) ∂P = ∫ y, ∫ r, Φ (y, r) ∂(P.map R) ∂(P.map Y) := by
  have hmap : P.map (fun ω => (Y ω, R ω)) = (P.map Y).prod (P.map R) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hR.aemeasurable).1 hind
  rw [← integral_prod _ hint, ← hmap, integral_map (hY.prodMk hR).aemeasurable
    hΦ.aestronglyMeasurable]

lemma ouCovariance_factor {u s t : ℝ} (hu : u ≤ s) (hst : s ≤ t) :
    ouCovariance θ σ u t = exp (-θ * (t - s)) * ouCovariance θ σ u s := by
  rw [ouCovariance, ouCovariance, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - u),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u)]
  have e1 : exp (-θ * (t - u)) = exp (-θ * (t - s)) * exp (-θ * (s - u)) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (-θ * (t + u)) = exp (-θ * (t - s)) * exp (-θ * (s + u)) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2]; ring

-- The Gaussian law of the increment `X t - e^{-θ(t-s)} X s`.
lemma hasLaw_increment {X : ℝ≥0 → Ω → ℝ} (hX : IsOrnsteinUhlenbeckFromZero θ σ X P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => X t ω - exp (-θ * (t - s)) * X s ω)
      (gaussianReal 0 (σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * (t - s)))).toNNReal) P := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  set c := exp (-θ * (t - s))
  have hG : HasGaussianLaw (fun ω => X t ω - c * X s ω) P := by
    have := (hX.isGaussianProcess.hasGaussianLaw_prodMk (s := t) (t := s)).map_fun
      (ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ)
    simpa using this
  have hs := (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  have hmean : P[fun ω => X t ω - c * X s ω] = 0 := by
    rw [integral_sub (ht.integrable one_le_two) ((hs.const_mul c).integrable one_le_two),
      integral_const_mul, hX.integral_eval, hX.integral_eval]
    ring
  have hvar : ∀ r, Var[X r; P] = σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * r)) := fun r ↦ by
    rw [← covariance_self (hX.isGaussianProcess.aemeasurable r), hX.covariance_eval,
      ouCovariance_self]
  have hst' : (s : ℝ) ≤ t := hst
  have hcov : cov[X s, X t; P] = c * Var[X s; P] := by
    rw [hvar, hX.covariance_eval, ouCovariance, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
    have e1 : exp (-θ * (t + s)) = c * exp (-2 * θ * s) := by
      simp only [c]; rw [← exp_add]; ring_nf
    rw [e1]; ring
  have hv : Var[fun ω => X t ω - c * X s ω; P] =
      σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * (t - s))) := by
    rw [variance_fun_sub ht (hs.const_mul c), covariance_const_mul_right,
      covariance_comm (X := X t), hcov, variance_const_mul, hvar, hvar]
    have hc2 : c ^ 2 = exp (-2 * θ * (t - s)) := by
      simp only [c]; rw [← exp_nat_mul]; ring_nf
    have e3 : exp (-2 * θ * (t - s)) * exp (-2 * θ * s) = exp (-2 * θ * t) := by
      rw [← exp_add]; ring_nf
    linear_combination (σ ^ 2 / (2 * θ)) * e3 -
      (σ ^ 2 / (2 * θ)) * (1 - exp (-2 * θ * s)) * hc2
  rw [hmean, hv]

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

lemma measurable_ouSemigroup {g : ℝ → ℝ} (hg : Continuous g) (h : ℝ) :
    Measurable (ouSemigroup θ σ g h) := by
  have hc : StronglyMeasurable (Function.uncurry fun z n : ℝ =>
      g (exp (-θ * h) * z + ouStd θ σ h * n)) :=
    (hg.comp (by fun_prop)).stronglyMeasurable
  exact (hc.integral_prod_right (ν := gaussianReal 0 1)).measurable

-- The transition operator written with the Gaussian law of the increment.
lemma integral_gaussianReal_eq_ouSemigroup (hθ : 0 < θ) {g : ℝ → ℝ} (hg : Measurable g) {h : ℝ}
    (hh : 0 ≤ h) (z : ℝ) :
    ∫ r, g (exp (-θ * h) * z + r)
        ∂gaussianReal 0 (σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h))).toNNReal =
      ouSemigroup θ σ g h z := by
  have hnn : 0 ≤ σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h)) := by
    rw [← ouStd_sq hθ hh]; positivity
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) (ouStd θ σ h)
  rw [mul_zero] at hmap
  have hm2 : gaussianReal 0 (σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * h))).toNNReal =
      (gaussianReal 0 1).map (fun x => ouStd θ σ h * x) := by
    rw [hmap]; congr 1; ext; rw [Real.coe_toNNReal _ hnn]; simp [ouStd_sq hθ hh]
  have hgm : AEStronglyMeasurable (fun r => g (exp (-θ * h) * z + r))
      ((gaussianReal 0 1).map (fun x => ouStd θ σ h * x)) :=
    (hg.comp (measurable_const_add _)).aestronglyMeasurable
  rw [hm2, integral_map (by fun_prop) hgm]
  rfl

end ProbabilityTheory.OrnsteinUhlenbeck

namespace ProbabilityTheory.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

lemma integrable_exp_abs_add (μ : ℝ) (v : ℝ≥0) (C K a : ℝ) :
    Integrable (fun x : ℝ => C * exp (K * |a + x|)) (gaussianReal μ v) := by
  rcases le_total 0 K with hK | hK
  · refine ((integrable_exp_mul_abs_gaussianReal μ v K).const_mul (|C| * exp (K * |a|))).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg C)
    nlinarith [abs_add_le a x]
  · refine (integrable_const (|C|)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg C)
      (exp_le_one_iff.2 (by nlinarith [abs_nonneg (a + x)]))

/-- **Markov property of the Ornstein–Uhlenbeck process, integrated form.** Let `X` be an
Ornstein–Uhlenbeck process started at `0` (`IsOrnsteinUhlenbeckFromZero θ σ X P`) with strongly
measurable coordinates, let `x₀` be a starting point, `g` continuous with `|g x| ≤ C e^{K|x|}` for
all `x`, for some `C` and `0 ≤ K`, `s ≤ t`, and `A` an event of the natural filtration of `X` at
time `s`. Then
`∫_A g (x₀ e^{-θt} + X t) dP = ∫_A ouSemigroup θ σ g (t - s) (x₀ e^{-θs} + X s) dP`.

Source: derived here: `X t - e^{-θ(t-s)} X s` is independent of the path up to `s` and Gaussian
with mean `0` and variance `σ² / (2θ) · (1 - e^{-2θ(t-s)})`. -/
theorem _root_.ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.setIntegral_eq_ouSemigroup
    {X : ℝ≥0 → Ω → ℝ} (hX : IsOrnsteinUhlenbeckFromZero θ σ X P)
    (hm : ∀ t, StronglyMeasurable (X t)) (x₀ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, |g x| ≤ C * exp (K * |x|)) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural X hm s] A) :
    ∫ ω in A, g (x₀ * exp (-θ * t) + X t ω) ∂P =
      ∫ ω in A, ouSemigroup θ σ g (t - s) (x₀ * exp (-θ * s) + X s ω) ∂P := by
  have hθ : 0 < θ := hX.rate_pos
  have := hX.isGaussianProcess.isProbabilityMeasure
  have hst' : (s : ℝ) ≤ t := hst
  set c := exp (-θ * ((t : ℝ) - s)) with hc
  set Y : Ω → Set.Iic s → ℝ := fun ω u => X u ω
  set R : Ω → ℝ := fun ω => X t ω - c * X s ω
  have hYm : Measurable Y := measurable_pi_iff.2 fun u => (hm (u : ℝ≥0)).measurable
  have hRm : Measurable R := (hm t).measurable.sub ((hm s).measurable.const_mul c)
  have hind : IndepFun Y R P := (indepFun_sub_path hX.isGaussianProcess c (fun u hu => by
      rw [hX.covariance_eval, hX.covariance_eval]
      exact ouCovariance_factor (NNReal.coe_le_coe.2 hu) hst')).symm
  have hRlaw := hasLaw_increment hX hst
  have hRmap : P.map R = gaussianReal 0 (σ ^ 2 / (2 * θ) *
      (1 - exp (-2 * θ * ((t : ℝ) - s)))).toNNReal := hRlaw.map_eq
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨A', hA', rfl⟩ := hA
  set z : (Set.Iic s → ℝ) → ℝ := fun y => x₀ * exp (-θ * s) + y ⟨s, Set.mem_Iic.2 le_rfl⟩
  have hzm : Measurable z := measurable_const.add (measurable_pi_apply _)
  set Φ : (Set.Iic s → ℝ) × ℝ → ℝ := fun p => A'.indicator 1 p.1 * g (c * z p.1 + p.2)
  have hΦm : Measurable Φ :=
    ((measurable_const.indicator hA').comp measurable_fst).mul
      (hg.measurable.comp ((measurable_const.mul (hzm.comp measurable_fst)).add measurable_snd))
  have hc1 : |c| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by nlinarith)
  have hΦint : Integrable Φ ((P.map Y).prod (P.map R)) := by
    have h1 : Integrable (fun y => C * exp (K * |z y|)) (P.map Y) := by
      rw [integrable_map_measure (by fun_prop) hYm.aemeasurable]
      exact (hX.hasLaw_eval s).integrable_comp (integrable_exp_abs_add _ _ C K _)
    have h2 : Integrable (fun r : ℝ => exp (K * |r|)) (P.map R) := by
      rw [hRmap]; exact integrable_exp_mul_abs_gaussianReal _ _ K
    refine (h1.mul_prod h2).mono' hΦm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |A'.indicator (1 : (Set.Iic s → ℝ) → ℝ) p.1| ≤ 1 := by
      by_cases hp : p.1 ∈ A' <;> simp [hp]
    have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
    have hg' : |g (c * z p.1 + p.2)| ≤ C * exp (K * |z p.1|) * exp (K * |p.2|) := by
      refine (hb _).trans ?_
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
      have := abs_add_le (c * z p.1) p.2
      rw [abs_mul] at this
      have := abs_nonneg (z p.1)
      nlinarith [mul_le_of_le_one_left (abs_nonneg (z p.1)) hc1]
    calc |A'.indicator 1 p.1| * |g (c * z p.1 + p.2)| ≤ 1 * |g (c * z p.1 + p.2)| :=
          mul_le_mul_of_nonneg_right hi (abs_nonneg _)
      _ ≤ C * exp (K * |z p.1|) * exp (K * |p.2|) := by rw [one_mul]; exact hg'
  -- the left side as an integral of `Φ (Y, R)`
  have hL : ∫ ω in Y ⁻¹' A', g (x₀ * exp (-θ * t) + X t ω) ∂P = ∫ ω, Φ (Y ω, R ω) ∂P := by
    rw [← integral_indicator (hYm hA')]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have he : exp (-θ * t) = c * exp (-θ * s) := by rw [hc, ← exp_add]; ring_nf
    by_cases hω : ω ∈ Y ⁻¹' A'
    · have hω' : Y ω ∈ A' := hω
      simp only [Φ, z, R, Y, Set.indicator_of_mem hω, Set.indicator_of_mem hω', Pi.one_apply,
        one_mul]
      congr 1; rw [he]; ring
    · have hω' : Y ω ∉ A' := hω
      simp only [Φ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω', zero_mul]
  -- the right side similarly
  have hR : ∫ ω in Y ⁻¹' A', ouSemigroup θ σ g (t - s) (x₀ * exp (-θ * s) + X s ω) ∂P =
      ∫ y, A'.indicator 1 y * ouSemigroup θ σ g (t - s) (z y) ∂(P.map Y) := by
    have hQm := measurable_ouSemigroup (θ := θ) (σ := σ) hg ((t : ℝ) - s)
    have hmeas : AEStronglyMeasurable
        (fun y => A'.indicator (1 : (Set.Iic s → ℝ) → ℝ) y * ouSemigroup θ σ g (t - s) (z y))
        (P.map Y) := ((measurable_const.indicator hA').mul (hQm.comp hzm)).aestronglyMeasurable
    rw [integral_map hYm.aemeasurable hmeas, ← integral_indicator (hYm hA')]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ Y ⁻¹' A'
    · have hω' : Y ω ∈ A' := hω
      simp only [z, Y, Set.indicator_of_mem hω, Set.indicator_of_mem hω', Pi.one_apply, one_mul]
    · have hω' : Y ω ∉ A' := hω
      simp only [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω', zero_mul]
  rw [hL, hR, integral_comp_of_indepFun hYm hRm hind hΦm hΦint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Φ]
  rw [integral_const_mul, hRmap, integral_gaussianReal_eq_ouSemigroup hθ hg.measurable
    (sub_nonneg.2 hst')]

end ProbabilityTheory.OrnsteinUhlenbeck
