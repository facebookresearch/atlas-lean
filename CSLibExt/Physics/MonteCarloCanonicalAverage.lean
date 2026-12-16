/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MonteCarloRate


/-!
# Monte Carlo estimator of a canonical average

Finite-sample expectation, variance, and deviation bounds, almost-sure consistency,
and the energy moments of a classical harmonic oscillator.

Source: N. Metropolis and S. Ulam, "The Monte Carlo Method", Journal of the American
Statistical Association 44 (1949), 335–341, doi:10.1080/01621459.1949.10483310.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open Cslib.MachineLearning.Sampling

namespace CSLibExt.Physics

private theorem finite_sample
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsProbabilityMeasure μ]
    (f : S → ℝ) (X : ℕ → Ω → S)
    (hX : ∀ k, Measurable (X k)) (hLaw : ∀ k, P.map (X k) = μ)
    (hIndep : iIndepFun X P) (hf : MemLp f 2 μ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ ω, mcEstimate f X n ω ∂P) = ∫ x, f x ∂μ ∧
    variance (mcEstimate f X n) P = (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ) ∧
    ∀ ε : ℝ, 0 < ε →
      P {ω | ε ≤ |mcEstimate f X n ω - ∫ x, f x ∂μ|} ≤
        ENNReal.ofReal ((∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) /
          ((n : ℝ) * ε ^ 2)) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hpres k : MeasurePreserving (X k) P μ := ⟨hX k, hLaw k⟩
  have hLp k : MemLp (f ∘ X k) 2 P := hf.comp_measurePreserving (hpres k)
  have hind : iIndepFun (fun k => f ∘ X k) P :=
    hIndep.comp₀ (fun _ => f) (fun k => (hX k).aemeasurable)
      (fun k => by rw [hLaw k]; exact hf.aemeasurable)
  have hid k : IdentDistrib (f ∘ X k) (f ∘ X 0) P P :=
    (IdentDistrib.mk (hX k).aemeasurable (hX 0).aemeasurable
      (by rw [hLaw k, hLaw 0])).comp_of_aemeasurable
      (by rw [hLaw k]; exact hf.aemeasurable)
  have hmean := integral_mcEstimate_of_integrable (hf.integrable (by norm_num)) hX hLaw hn0
  have hvar : variance (mcEstimate f X n) P =
      (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ) := by
    have h := MathlibExt.Probability.variance_sample_mean_of_iid
      (fun k => f ∘ X k) hind hid (hLp 0) n hn0
    have hv0 : variance (f ∘ X 0) P = variance f μ := by
      exact (hpres 0).variance_fun_comp hf.aemeasurable
    rw [hv0, variance_eq_integral hf.aemeasurable] at h
    convert h using 1
    congr 1
    funext ω
    simp only [mcEstimate, Function.comp_apply, div_eq_mul_inv, mul_comm]
  refine ⟨hmean, hvar, ?_⟩
  have hlp : MemLp (mcEstimate f X n) 2 P :=
    (memLp_finsetSum (Finset.range n) (fun k _ => hLp k)).const_mul (n : ℝ)⁻¹
  intro ε hε
  have h := meas_ge_le_variance_div_sq (μ := P) hlp hε
  rw [hmean, hvar, div_div] at h
  exact h

private theorem gaussian_fourth (v : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  change (∫ x, ((fun x : ℝ => x) ^ 4) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (by simp) 4,
    mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  have he t : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
      (v * t * Real.exp (v * t ^ 2 / 2)) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_mul (v : ℝ)).div_const 2).exp
    simp only [Pi.pow_apply, id_eq] at h
    convert h using 1
    ring
  have d1 : deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) =
      fun t => v * t * Real.exp (v * t ^ 2 / 2) := funext fun t => (he t).deriv
  have d2 : deriv (fun t : ℝ => v * t * Real.exp (v * t ^ 2 / 2)) =
      fun t => ((v : ℝ) + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
    ext t
    have h := (((hasDerivAt_id t).const_mul (v : ℝ)).mul (he t)).deriv
    simp only [id_eq] at h
    convert h using 1
    ring
  have d3 : deriv (fun t : ℝ => ((v : ℝ) + v ^ 2 * t ^ 2) *
      Real.exp (v * t ^ 2 / 2)) =
      fun t => (3 * (v : ℝ) ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
    ext t
    have h := (((hasDerivAt_const t (v : ℝ)).add
      (((hasDerivAt_id t).pow 2).const_mul ((v : ℝ) ^ 2))).mul (he t)).deriv
    simp only [Pi.add_apply, Pi.pow_apply, id_eq] at h
    convert h using 1
    ring
  rw [iteratedDeriv_succ', d1, iteratedDeriv_succ', d2,
    iteratedDeriv_succ', d3, iteratedDeriv_one]
  have hd := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)).add
    (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul ((v : ℝ) ^ 3))).mul (he 0)).deriv
  simpa [Pi.mul_def, Pi.add_def] using hd

private theorem oscillator (κ T k_B : ℝ) (hκ : 0 < κ) (hT : 0 < T) (hk : 0 < k_B) :
    let ν : Measure ℝ := gaussianReal 0 (k_B * T / κ).toNNReal
    let U : ℝ → ℝ := fun x => κ * x ^ 2 / 2
    (∫ x, U x ∂ν) = k_B * T / 2 ∧
    (∫ x, (U x - k_B * T / 2) ^ 2 ∂ν) = (k_B * T) ^ 2 / 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (variance (mcEstimate U (fun k x => x k) n)
        (Measure.infinitePi fun _ : ℕ => ν)) =
          Real.sqrt (2 / (n : ℝ)) * (k_B * T / 2) := by
  dsimp only
  let v := (k_B * T / κ).toNNReal
  let ν := gaussianReal 0 v
  let U : ℝ → ℝ := fun x => κ * x ^ 2 / 2
  have hv : (v : ℝ) = k_B * T / κ := Real.coe_toNNReal _ (le_of_lt (div_pos (mul_pos hk hT) hκ))
  have h4 : Integrable (fun x : ℝ => x ^ 4) ν := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow
      (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, sq_abs] using h
  have hx : MemLp (fun x : ℝ => x ^ 2) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using h4
  have h2 : (∫ x, x ^ 2 ∂ν) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  have hm4 : (∫ x, x ^ 4 ∂ν) = 3 * (v : ℝ) ^ 2 := gaussian_fourth v
  have hU : MemLp U 2 ν := by
    simpa only [U, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hx.const_mul (κ / 2)
  have hmean : (∫ x, U x ∂ν) = k_B * T / 2 := by
    rw [show U = (fun x : ℝ => κ * x ^ 2 / 2) from rfl,
      integral_div, integral_const_mul, h2, hv]
    field_simp
  have hcenter : (∫ x, (U x - k_B * T / 2) ^ 2 ∂ν) = (k_B * T) ^ 2 / 2 := by
    have heq : (fun x => (U x - k_B * T / 2) ^ 2) =
        fun x => (κ ^ 2 / 4 * x ^ 4 - κ * (k_B * T) / 2 * x ^ 2) + (k_B * T / 2) ^ 2 := by
      funext x
      dsimp only [U]
      ring
    have hs : Integrable (fun x => κ ^ 2 / 4 * x ^ 4 - κ * (k_B * T) / 2 * x ^ 2) ν := by
      simpa only [Pi.sub_def] using
        (h4.const_mul (κ ^ 2 / 4)).sub ((hx.integrable (by norm_num)).const_mul (κ * (k_B * T) / 2))
    rw [heq, integral_add hs (integrable_const _),
      integral_sub (h4.const_mul _) ((hx.integrable (by norm_num)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, hm4, h2, hv]
    simp only [probReal_univ]
    field_simp
    ring
  refine ⟨hmean, hcenter, ?_⟩
  intro n hn
  have h := (finite_sample (Measure.infinitePi fun _ : ℕ => ν) ν U
    (fun k x => x k) (fun k => measurable_pi_apply k)
    (fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).map_eq)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)) hU n hn).2.1
  rw [hmean, hcenter] at h
  rw [h]
  have heq : (k_B * T) ^ 2 / 2 / (n : ℝ) = (2 / (n : ℝ)) * (k_B * T / 2) ^ 2 := by ring
  rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- For measurable independent samples `X` with common equilibrium law `μ`, `mcEstimate f X n`
is the mean of the observable over the first `n` samples, indexed from zero. Writing
`I = ∫ f dμ` and `σ² = ∫ (f - I)² dμ`, square integrability gives expectation `I`, variance
`σ² / n`, and deviation probability at most `σ² / (n * ε²)` for `n ≥ 1` and `ε > 0`.
Almost-sure convergence to `I` requires only integrability; no measurability assumption on
`f` beyond that supplied by integrability is imposed.

For positive spring constant `κ`, temperature `T`, and Boltzmann constant `k_B`, take the position
law in the oscillator model to be `gaussianReal 0 (k_B * T / κ).toNNReal`. The potential energy
`κ * x² / 2` has mean `k_B * T / 2` and variance `(k_B * T)² / 2`; on the independent product sample
space, the estimator's standard deviation is `sqrt (2 / n)` times that mean.

The sample-mean identities, Chebyshev inequality, and strong law apply to `f ∘ X k`.
The oscillator clause samples the coordinates of the independent product measure
`Measure.infinitePi fun _ => ν` of the Gaussian position law. Correlated Markov-chain
samples are outside the assumptions.

Source: N. Metropolis and S. Ulam, "The Monte Carlo Method", Journal of the American
Statistical Association 44 (1949), 335–341, doi:10.1080/01621459.1949.10483310. -/
public theorem monteCarlo_canonicalAverage
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsProbabilityMeasure μ]
    (f : S → ℝ) (X : ℕ → Ω → S)
    (hX : ∀ k, Measurable (X k)) (hLaw : ∀ k, P.map (X k) = μ)
    (hIndep : iIndepFun X P) :
    let I : ℝ := ∫ x, f x ∂μ
    let σ2 : ℝ := ∫ x, (f x - I) ^ 2 ∂μ
    (MemLp f 2 μ → ∀ n : ℕ, 1 ≤ n →
      (∫ ω, mcEstimate f X n ω ∂P) = I ∧
      variance (mcEstimate f X n) P = σ2 / (n : ℝ) ∧
      ∀ ε : ℝ, 0 < ε →
        P {ω | ε ≤ |mcEstimate f X n ω - I|} ≤
          ENNReal.ofReal (σ2 / ((n : ℝ) * ε ^ 2))) ∧
    (Integrable f μ → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => mcEstimate f X n ω) atTop (𝓝 I)) ∧
    (∀ κ T k_B : ℝ, 0 < κ → 0 < T → 0 < k_B →
      let ν : Measure ℝ := gaussianReal 0 (k_B * T / κ).toNNReal
      let U : ℝ → ℝ := fun x => κ * x ^ 2 / 2
      (∫ x, U x ∂ν) = k_B * T / 2 ∧
      (∫ x, (U x - k_B * T / 2) ^ 2 ∂ν) = (k_B * T) ^ 2 / 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        Real.sqrt (variance (mcEstimate U (fun k x => x k) n)
          (Measure.infinitePi fun _ : ℕ => ν)) =
            Real.sqrt (2 / (n : ℝ)) * (k_B * T / 2))
    := by
  dsimp only
  refine ⟨fun hf n hn => finite_sample P μ f X hX hLaw hIndep hf n hn, ?_, oscillator⟩
  intro hf
  exact tendsto_mcEstimate_of_integrable hf hX hLaw (fun i j hij => hIndep.indepFun hij)

end CSLibExt.Physics
