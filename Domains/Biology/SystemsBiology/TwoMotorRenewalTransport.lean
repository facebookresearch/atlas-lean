/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Tactic.Ring

/-! # Which motor reattaches in a two-motor transport cycle? -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace TwoMotorRenewalTransport

private noncomputable def mix (p : unitInterval) (a b : Measure ℝ) : Measure ℝ :=
  unitInterval.toNNReal p • a + unitInterval.toNNReal (σ p) • b

private theorem integrable_mix {a b : Measure ℝ} {f : ℝ → ℝ} (p : unitInterval)
    (ha : Integrable f a) (hb : Integrable f b) : Integrable f (mix p a b) :=
  ha.smul_measure_nnreal.add_measure hb.smul_measure_nnreal

private theorem integral_mix {a b : Measure ℝ} {f : ℝ → ℝ} (p : unitInterval)
    (ha : Integrable f a) (hb : Integrable f b) :
    ∫ x, f x ∂mix p a b = p * (∫ x, f x ∂a) + (1 - (p : ℝ)) * (∫ x, f x ∂b) := by
  rw [mix, integral_add_measure ha.smul_measure_nnreal hb.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

/-- With probability `p` motor one detaches first, otherwise motor two does. In branch `i`
the motor reattaches with probability `qᵢ`, causing a centered Gaussian displacement of variance
`sᵢ`; complete detachment causes displacement zero at that transition. The law is the mixture
with weights `p*q₁`, `(1-p)*q₂`, and the remaining mass at zero. Here `p`, `q₁`, `q₂` lie in
`[0,1]`, and both Gaussian variances are nonnegative.

Sources:
- Klobusicky, Fricks and Kramer, [§4.3.3–4.4, (57)–(61)](https://arxiv.org/abs/2007.02169).
  The branch variances there are the two reciprocal stiffness ratios divided by four. -/
noncomputable def reattachmentJumpLaw (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) : Measure ℝ :=
  unitInterval.toNNReal p •
      (unitInterval.toNNReal q₁ • gaussianReal 0 s₁ + unitInterval.toNNReal (σ q₁) •
        Measure.dirac 0) +
    unitInterval.toNNReal (σ p) •
      (unitInterval.toNNReal q₂ • gaussianReal 0 s₂ + unitInterval.toNNReal (σ q₂) •
        Measure.dirac 0)

/-- For first-detachment probability `p`, branch return probabilities `q₁,q₂` in `[0,1]`
and nonnegative branch variances `s₁,s₂`, the unconditional reattachment jump law has mass one.

Sources:
- Klobusicky, Fricks and Kramer, [§4.4, (58), (61)](https://arxiv.org/abs/2007.02169). -/
instance isProbabilityMeasure_reattachmentJumpLaw (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    IsProbabilityMeasure (reattachmentJumpLaw p q₁ q₂ s₁ s₂) := by
  unfold reattachmentJumpLaw
  infer_instance

private theorem integrate_jump {f : ℝ → ℝ} (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0)
    (h₁ : Integrable f (gaussianReal 0 s₁)) (h₂ : Integrable f (gaussianReal 0 s₂))
    (hz : f 0 = 0) :
    ∫ x, f x ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂ =
      p * (q₁ * ∫ x, f x ∂gaussianReal 0 s₁) +
        (1 - (p : ℝ)) * (q₂ * ∫ x, f x ∂gaussianReal 0 s₂) := by
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  change (∫ x, f x ∂mix p (mix q₁ (gaussianReal 0 s₁) (Measure.dirac 0))
    (mix q₂ (gaussianReal 0 s₂) (Measure.dirac 0))) = _
  rw [integral_mix p (integrable_mix q₁ h₁ hd) (integrable_mix q₂ h₂ hd),
    integral_mix q₁ h₁ hd, integral_mix q₂ h₂ hd, integral_dirac, hz]
  ring

/-- For first-detachment probability `p` and branch return probabilities `q₁,q₂` in `[0,1]`,
with centered Gaussian reattachment jumps of nonnegative variances `s₁,s₂` and zero jump upon
complete detachment, the unconditional jump has mean zero and variance
`p*q₁*s₁ + (1-p)*q₂*s₂`.

Sources:
- Klobusicky, Fricks and Kramer, [§4.3.3–4.4, (57)–(61)](https://arxiv.org/abs/2007.02169).
  The moment identity is derived here by conditioning on the identity of the detached motor. -/
theorem reattachmentJump_moments (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    (∫ x, x ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂) = 0 ∧
      Var[id; reattachmentJumpLaw p q₁ q₂ s₁ s₂] =
        (p : ℝ) * q₁ * s₁ + (1 - (p : ℝ)) * q₂ * s₂ := by
  have hL (s : ℝ≥0) : MemLp id 2 (gaussianReal 0 s) := memLp_id_gaussianReal' 2 (by simp)
  have h₀ := integrate_jump (f := id) p q₁ q₂ s₁ s₂ ((hL s₁).integrable (by norm_num))
    ((hL s₂).integrable (by norm_num)) rfl
  simp only [id_eq, integral_id_gaussianReal, mul_zero, add_zero] at h₀
  refine ⟨h₀, ?_⟩
  have hs (s : ℝ≥0) : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 s) = s := by
    simpa only [variance_eq_integral measurable_id.aemeasurable, id_eq, integral_id_gaussianReal,
      sub_zero] using (variance_id_gaussianReal (μ := 0) (v := s))
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable h₀]
  change (∫ x, x ^ 2 ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂) = _
  rw [integrate_jump (f := fun x ↦ x ^ 2) p q₁ q₂ s₁ s₂ (hL s₁).integrable_sq
      (hL s₂).integrable_sq (by norm_num), hs, hs]
  ring

/-- For `p,q₁,q₂` in `[0,1]` and nonnegative `s₁,s₂`, using the marginal return probability
in both branches changes the jump-variance calculation: the true variance minus the product
of separately averaged return probability and jump variance is
`p*(1-p)*(q₁-q₂)*(s₁-s₂)`.

Sources:
- Derived from Klobusicky, Fricks and Kramer, [§4.4, (57)–(61)](https://arxiv.org/abs/2007.02169),
  by comparison with the reattachment term in §5.3, (83). -/
theorem reattachmentJump_variance_sub_product (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    Var[id; reattachmentJumpLaw p q₁ q₂ s₁ s₂] -
      ((p : ℝ) * q₁ + (1 - (p : ℝ)) * q₂) * (p * s₁ + (1 - (p : ℝ)) * s₂) =
      p * (1 - (p : ℝ)) * ((q₁ : ℝ) - q₂) * ((s₁ : ℝ) - s₂) := by
  rw [(reattachmentJump_moments ..).2]
  ring

private theorem jump_memLp (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    MemLp id 2 (reattachmentJumpLaw p q₁ q₂ s₁ s₂) := by
  have hg (s : ℝ≥0) : MemLp id 2 (gaussianReal 0 s) := memLp_id_gaussianReal' 2 (by simp)
  have hd : MemLp (id : ℝ → ℝ) 2 (Measure.dirac 0) := by simp
  have mixLp {a b : Measure ℝ} (w : unitInterval) (ha : MemLp id 2 a) (hb : MemLp id 2 b) :
      MemLp id 2 (mix w a b) := ha.smul_measure_nnreal.add_measure hb.smul_measure_nnreal
  exact mixLp p (mixLp q₁ (hg s₁) hd) (mixLp q₂ (hg s₂) hd)

/-- In the equal-stiffness, equal-return-probability case, let the baseline duration `T` and
pre-reattachment displacement `M` have a common law in returning and terminal cycles. Both are
square-integrable under a probability measure `μ`, with `0 < E[T]`. The independent jump is
centered Gaussian of variance `1/4` on return and zero otherwise; `0 < q < 1` is the return
probability in either branch and `p ∈ [0,1]` the first-detachment probability. The unconditional
and returning cycle ratios `E[M + jump]/E[T]` coincide. Their residual variances per twice the
mean duration differ in absolute value by at most `1/(8 E[T])`. Identical motors have `p = 1/2`.

Sources:
- Klobusicky, Fricks and Kramer, [Corollary 1 and §5.3.3](https://arxiv.org/abs/2007.02169). -/
theorem identical_motor_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (T M : Ω → ℝ) (ht : MemLp T 2 μ) (hm : MemLp M 2 μ)
    (hpos : 0 < μ[T]) (p q : unitInterval) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) :
    let J := reattachmentJumpLaw p q q (1 / 4) (1 / 4)
    let A := gaussianReal 0 (1 / 4)
    let v := fun L : Measure ℝ ↦
      (∫ z : Ω × ℝ, M z.1 + z.2 ∂μ.prod L) / (∫ z : Ω × ℝ, T z.1 ∂μ.prod L)
    let D := fun L : Measure ℝ ↦ Var[fun z : Ω × ℝ ↦ (M z.1 + z.2) - v L * T z.1; μ.prod L] /
      (2 * ∫ z : Ω × ℝ, T z.1 ∂μ.prod L)
    v J = v A ∧ |D J - D A| ≤ 1 / (8 * μ[T]) := by
  intro J A v D
  let v₀ := μ[M] / μ[T]
  have dur (L : Measure ℝ) [IsProbabilityMeasure L] : (∫ z : Ω × ℝ, T z.1 ∂μ.prod L) = μ[T] := by
    rw [integral_fun_fst]; simp
  have speed (L : Measure ℝ) [IsProbabilityMeasure L] (hL : MemLp id 2 L)
      (h₀ : (∫ x, x ∂L) = 0) : v L = v₀ := by
    change (∫ z : Ω × ℝ, M z.1 + z.2 ∂μ.prod L) / _ = _
    have h' : Integrable (fun z : Ω × ℝ ↦ z.2) (μ.prod L) :=
      (hL.integrable (by norm_num)).comp_snd μ
    rw [integral_add ((hm.integrable (by norm_num)).comp_fst L) h',
      integral_fun_fst, integral_fun_snd (fun x : ℝ ↦ x), h₀, dur]
    simp [v₀]
  have disp (L : Measure ℝ) [IsProbabilityMeasure L] (hL : MemLp id 2 L) (hv : v L = v₀) :
      D L = (Var[fun ω ↦ M ω - v₀ * T ω; μ] + Var[id; L]) / (2 * μ[T]) := by
    change Var[fun z : Ω × ℝ ↦ M z.1 + z.2 - v L * T z.1; μ.prod L] / _ = _
    rw [dur, hv, show (fun z : Ω × ℝ ↦ M z.1 + z.2 - v₀ * T z.1) =
        fun z ↦ (M z.1 - v₀ * T z.1) + id z.2 by funext z; simp only [id_eq]; ring,
      variance_add_prod (X := fun ω ↦ M ω - v₀ * T ω) (Y := id) (hm.sub (ht.const_mul v₀)) hL]
  have j₂ := jump_memLp p q q (1/4) (1/4)
  have a₂ : MemLp id 2 A := memLp_id_gaussianReal' 2 (by simp)
  have jmom := reattachmentJump_moments p q q (1/4) (1/4)
  have vj := speed J j₂ jmom.1
  have va := speed A a₂ integral_id_gaussianReal
  refine ⟨vj.trans va.symm, ?_⟩
  rw [disp J j₂ vj, disp A a₂ va, jmom.2, variance_id_gaussianReal]
  have scale : 0 < 8 * μ[T] := by positivity
  have eqn (s : ℝ) : (s + ((p : ℝ) * q * (1/4 : ℝ≥0) + (1 - (p : ℝ)) * q * (1/4 : ℝ≥0))) /
      (2 * μ[T]) - (s + (1/4 : ℝ≥0)) / (2 * μ[T]) = -((1 - (q : ℝ)) / (8 * μ[T])) := by
    push_cast
    ring
  rw [eqn, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hq'.le) scale.le)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 hq.le) scale.le

/-- Motor one detaches first with probability `0 < p < 1`. In branches one and two the return
probabilities `q₁,q₂` are positive and at most one, the mean durations `t₁,t₂` are positive,
and the mean displacements `m₁,m₂` are real. The comparison uses the same branch means before
and after conditioning on return: within each branch, conditioning preserves both the mean
duration and the mean displacement. Only the branch weights can change.
The unconditional mean-displacement/mean-time ratio equals the return-weighted ratio exactly
when the return probabilities agree or the branch mean speeds agree, `m₁*t₂ = m₂*t₁`.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2–5.3, (76), (78), (86)](https://arxiv.org/abs/2007.02169).
  The equality criterion is derived here by cross-multiplication. -/
theorem velocity_eq_iff (p q₁ q₂ : unitInterval) (m₁ m₂ t₁ t₂ : ℝ)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (h₁ : 0 < (q₁ : ℝ)) (h₂ : 0 < (q₂ : ℝ))
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (p * m₁ + (1 - (p : ℝ)) * m₂) / (p * t₁ + (1 - (p : ℝ)) * t₂) =
      (p * (q₁ : ℝ) * m₁ + (1 - (p : ℝ)) * q₂ * m₂) /
        (p * (q₁ : ℝ) * t₁ + (1 - (p : ℝ)) * q₂ * t₂) ↔
      (q₁ : ℝ) = q₂ ∨ m₁ * t₂ = m₂ * t₁ := by
  have hp₂ : 0 < 1 - (p : ℝ) := sub_pos.mpr hp'
  rw [div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero,
    show ((p : ℝ) * m₁ + (1 - p) * m₂) * (p * (q₁ : ℝ) * t₁ + (1 - p) * q₂ * t₂) -
        (p * (q₁ : ℝ) * m₁ + (1 - p) * q₂ * m₂) * (p * t₁ + (1 - p) * t₂) =
        (p * (1 - (p : ℝ))) * ((q₂ : ℝ) - q₁) * (m₁ * t₂ - m₂ * t₁) by ring]
  simp [mul_eq_zero, hp.ne', hp₂.ne', sub_eq_zero, eq_comm (a := (q₂ : ℝ))]

/-- Start with both motors attached. Their first-detachment clocks have positive rates `d₁,d₂`.
After motor `i` detaches, the survivor's detachment clock (rate `bᵢ > 0`) competes with the
reattachment clock (rate `aᵢ > 0`). All races use independent exponential clocks. Mixing the
two probabilities of complete detachment by the first-race winner gives
`(d₁/(d₁+d₂))*(b₁/(b₁+a₁)) + (1-d₁/(d₁+d₂))*(b₂/(b₂+a₂))`.

Sources:
- Klobusicky, Fricks and Kramer, [§4.3–5.1, (51), (58), (71)](https://arxiv.org/abs/2007.02169). -/
theorem cycle_detachment_probability {d₁ d₂ a₁ a₂ b₁ b₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    let race := fun d a ↦ ((expMeasure d).prod (expMeasure a)).real {z : ℝ × ℝ | z.1 < z.2}
    let p : unitInterval := ⟨race d₁ d₂, by
      rw [show race d₁ d₂ = d₁ / (d₁ + d₂) from prod_expMeasure_real_lt hd₁ hd₂]
      exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩
    (∫ i : Bool, (if i then race b₁ a₁ else race b₂ a₂) ∂bernoulliMeasure true false p) =
      d₁ / (d₁ + d₂) * (b₁ / (b₁ + a₁)) + (1 - d₁ / (d₁ + d₂)) * (b₂ / (b₂ + a₂)) := by
  intro race p
  rw [integral_bernoulliMeasure]
  change race d₁ d₂ * race b₁ a₁ + (1 - race d₁ d₂) * race b₂ a₂ = _
  simp only [race, prod_expMeasure_real_lt hd₁ hd₂, prod_expMeasure_real_lt hb₁ ha₁,
    prod_expMeasure_real_lt hb₂ ha₂]

/-- The residence times of one cycle have the product law of an exponential time at rate `d`
in the doubly attached state and a mixture of exponentials at rates `r₁,r₂` in the singly
attached state, with weights `p` and `1-p`. Here `p ∈ [0,1]` is the probability that motor one
detaches first. The three rates must be positive for this to describe residence times.

Sources:
- Klobusicky, Fricks and Kramer, [§4.4, (59)–(60)](https://arxiv.org/abs/2007.02169). -/
noncomputable def residenceLaw (p : unitInterval) (d r₁ r₂ : ℝ) : Measure (ℝ × ℝ) :=
  (expMeasure d).prod (unitInterval.toNNReal p • expMeasure r₁ +
    unitInterval.toNNReal (σ p) • expMeasure r₂)

/-- In `residenceLaw`, the holding time with both motors attached is exponential with positive
rate `d` and is independent of the subsequent holding time with one motor attached. The latter
is a mixture of exponentials with positive rates `r₁,r₂` and weights `p,1-p`, where `p ∈ [0,1]`.
The mean cycle duration is `1/d + p/r₁ + (1-p)/r₂`. Its variance is `1/d² + p/r₁² + (1-p)/r₂²`
plus the between-branch variance `p*(1-p)*(1/r₁-1/r₂)²`.

Sources:
- Klobusicky, Fricks and Kramer, [Proposition 3, (80), (82)](https://arxiv.org/abs/2007.02169). -/
theorem cycle_time_moments (p : unitInterval) {d r₁ r₂ : ℝ}
    (hd : 0 < d) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    (∫ z, z.1 + z.2 ∂residenceLaw p d r₁ r₂) = d⁻¹ + p / r₁ + (1 - (p : ℝ)) / r₂ ∧
    Var[fun z ↦ z.1 + z.2; residenceLaw p d r₁ r₂] = d⁻¹ ^ 2 + p / r₁ ^ 2 +
      (1 - (p : ℝ)) / r₂ ^ 2 + p * (1 - (p : ℝ)) * (r₁⁻¹ - r₂⁻¹) ^ 2 := by
  let S := mix p (expMeasure r₁) (expMeasure r₂)
  let _ := isProbabilityMeasure_expMeasure hd
  let _ := isProbabilityMeasure_expMeasure h₁
  let _ := isProbabilityMeasure_expMeasure h₂
  have : IsProbabilityMeasure S := by unfold S mix; infer_instance
  have hL {r : ℝ} (hr : 0 < r) : MemLp (fun x : ℝ ↦ x) 2 (expMeasure r) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_expMeasure hr 2)
  have sL : MemLp (fun x : ℝ ↦ x) 2 S :=
    (hL h₁).smul_measure_nnreal.add_measure (hL h₂).smul_measure_nnreal
  have sm : (∫ x, x ∂S) = p * r₁⁻¹ + (1 - (p : ℝ)) * r₂⁻¹ := by
    rw [integral_mix (f := fun x : ℝ ↦ x) p (integrable_id_expMeasure h₁)
      (integrable_id_expMeasure h₂)]
    simp only [integral_id_expMeasure h₁, integral_id_expMeasure h₂]
  have sm₂ : (∫ x, x ^ 2 ∂S) = p * (2 / r₁ ^ 2) + (1 - (p : ℝ)) * (2 / r₂ ^ 2) := by
    rw [integral_mix p (integrable_pow_expMeasure h₁ 2) (integrable_pow_expMeasure h₂ 2),
      integral_sq_expMeasure h₁, integral_sq_expMeasure h₂]
  constructor
  · change (∫ z : ℝ × ℝ, z.1 + z.2 ∂(expMeasure d).prod S) = _
    rw [integral_add (((hL hd).integrable (by norm_num)).comp_fst S)
      ((sL.integrable (by norm_num)).comp_snd (expMeasure d)),
      integral_fun_fst (fun x : ℝ ↦ x), integral_fun_snd (fun x : ℝ ↦ x), sm,
      integral_id_expMeasure hd]
    simp only [probReal_univ, one_smul, div_eq_mul_inv]; ring
  · change Var[fun z : ℝ × ℝ ↦ z.1 + z.2; (expMeasure d).prod S] = _
    rw [variance_add_prod (hL hd) sL, variance_eq_sub sL]
    change Var[id; expMeasure d] + ((∫ x, x ^ 2 ∂S) - (∫ x, x ∂S) ^ 2) = _
    rw [variance_id_expMeasure hd, sm₂, sm]
    ring

end TwoMotorRenewalTransport
