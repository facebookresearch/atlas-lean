/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic
public import Domains.Biology.Epidemiology.SIR
import Domains.Biology.Epidemiology.SIRExistence
import MathlibExt.Probability.Distributions.UniformMGF
import MathlibExt.Probability.Moments.StrictJensenMGF
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SIR epidemics with uncertain inputs: early growth and expected trajectories

A random input `z`, a real random variable on a probability space `(Ω, P)`, enters the SIR model
`S' = -β(z) S I`, `I' = β(z) S I - γ I` through its contact rate or through its initial data. For
contact rate `b`, susceptible fraction `S₀`, recovery rate `γ` and initial prevalence `I₀`,
`earlyPrevalence b γ S₀ I₀ t = I₀ e^{(b S₀ - γ) t}` is the prevalence of the initial exponential
phase, during which the susceptible fraction is taken to stay at `S₀`: it solves
`I' = (b S₀ - γ) I` with `I(0) = I₀` (`hasDerivAt_earlyPrevalence`, `earlyPrevalence_zero`).

For a probability measure `P`, a real random variable `z` and real `β`, `α`, `γ`, `S₀`, `I₀`,
`expected_sir_with_uncertain_inputs` states the following.

1. For the contact rate `β + α z` and every time `t`, the expectation of
   `I₀ e^{((β + α z) S₀ - γ) t}` is `I₀ e^{(β S₀ - γ) t} W(t)`, where
   `W(t) = mgf z P (α S₀ t)` is the expectation of `e^{α z S₀ t}` (Mathlib's Bochner integral,
   so both sides are `0` when `e^{α z S₀ t}` is not integrable and `I₀ ≠ 0`). For `I₀ ≥ 0` the
   same holds with both expectations taken in `[0, ∞]`, where they may be `∞`.
2. If `α > 0`, `S₀ > 0` and `z` is integrable with mean `0` and not almost surely constant, then
   for every `t > 0` the expectation of `e^{α z S₀ t}`, taken in `[0, ∞]`, is larger than `1`, and
   so is `W(t)` when `e^{α z S₀ t}` is integrable. If `z` is uniform on `[-1, 1]`, then
   `W(t) = sinh (α S₀ t) / (α S₀ t)` whenever `α S₀ t ≠ 0`.
3. For the contact rate `β`, the initial prevalence `I₀ + μ z` with any real `μ`, and `z`
   integrable, the expectation of `(I₀ + μ z) e^{(β S₀ - γ) t}` is
   `(I₀ + μ E[z]) e^{(β S₀ - γ) t}` for every `t`.
4. Let `(S_k, I_k, R_k)`, for `k` in a finite type, solve the SIR model
   `S' = -β_k S I / N`, `I' = β_k S I / N - γ_k I`, `R' = γ_k I` (`SIR.IsSolution β_k γ_k N`; the
   normalized model of the source is `N = 1`), and let `p_k` be real weights. Write
   `S̄ = ∑ p_k S_k`, `Ī = ∑ p_k I_k`, `R̄ = ∑ p_k R_k` and `J_k = p_k I_k`. At every time `t ≥ 0`
   with `S̄(t) ≠ 0`, with `β̃_k = S_k β_k / S̄`,
   `S̄' = -S̄ ∑ β̃_k J_k / N`, `Ī' = S̄ ∑ β̃_k J_k / N - ∑ γ_k J_k`, `R̄' = ∑ γ_k J_k` and
   `J_k' = S̄ β̃_k J_k / N - γ_k J_k`. For two realizations, with `I_d = p₁ I₁` and
   `I_u = p₂ I₂`, this is the system `S̄' = -S̄ (β̃₁ I_d + β̃₂ I_u) / N`,
   `I_d' = S̄ β̃₁ I_d / N - γ₁ I_d`, `I_u' = S̄ β̃₂ I_u / N - γ₂ I_u` and
   `R̄' = γ₁ I_d + γ₂ I_u`.

## Main results

* `expected_sir_with_uncertain_inputs`: **Expected SIR dynamics with uncertain inputs**, the
  four items above.

## Implementation notes

Expectations are Bochner integrals, which are `0` for non-integrable functions. Item 1 for `I₀ ≥ 0`
and item 2 also take the expectations of the nonnegative random variables in `[0, ∞]`, as lower
Lebesgue integrals of `ENNReal.ofReal` of them, which may be `∞`. "Mean `0`" is read as
`Integrable z P` and `∫ ω, z ω ∂P = 0`, and "not almost surely constant" as
`¬∃ c, z =ᵐ[P] fun _ => c`. Item 2 rests on the strict Jensen inequality
`ProbabilityTheory.ofReal_exp_mul_integral_lt_lintegral` and the uniform case on
`MeasureTheory.pdf.IsUniform.mgf_of_Icc_neg_one_one`. In item 4 the weights are any reals, and
`β̃_k` divides by `S̄(t)`, which is why the identities are stated where `S̄(t) ≠ 0`; when the
weights are nonnegative and sum to `1` and every `S_k(0) > 0`, `S̄(t) > 0` at every `t ≥ 0`
(`sum_mul_susceptible_pos`).

Also documented: `earlyPrevalence_zero` and `hasDerivAt_earlyPrevalence`, which say that the
early-phase prevalence solves the linearized equation from `I₀`, and `sum_mul_susceptible_pos`. The
lemmas behind the four items are private: the stating theorem states them.

## References

* G. Albi, L. Pareschi and M. Zanella, "Control with uncertain data of socially structured
  compartmental epidemic models", J. Math. Biol. 82 (2021), article 63, the published version,
  read in its open-access full text on Europe PMC (PMC8141280), which has no page numbers:
  section "Control of epidemic dynamics with uncertainties", subsection "Socially structured
  models with uncertain inputs", Eqs. (18)–(23) and Remark 1.
  https://doi.org/10.1007/s00285-021-01617-y
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.Biology.Epidemiology

namespace Domains.Biology.Epidemiology.UncertainInputSIR

/-- **Early-phase SIR prevalence.** The exponential `I₀ e^{(b S₀ - γ) t}` at time `t`, for
contact rate `b`, susceptible fraction `S₀`, recovery rate `γ` and initial prevalence `I₀`, all
real.

The source's version: `I(z, t) = I₀ e^{(β + α z) S₀ t - γ t}` for the contact rate
`b = β + α z`, and `I(z, t) = (I₀ + μ z) e^{β S₀ t - γ t}` for the initial prevalence `I₀ + μ z`.

Source: G. Albi, L. Pareschi and M. Zanella, J. Math. Biol. 82 (2021), article 63 (the published
version, read in its open-access full text on Europe PMC), subsection "Socially structured models
with uncertain inputs", the displayed solutions before Eqs. (19) and (20); the source attributes
the first to Roberts (2013). -/
noncomputable def earlyPrevalence (b γ S₀ I₀ t : ℝ) : ℝ :=
  I₀ * exp ((b * S₀ - γ) * t)

/-- **Early-phase prevalence at time `0`.** For all real `b`, `γ`, `S₀` and `I₀`,
`earlyPrevalence b γ S₀ I₀ 0 = I₀`.

Source: derived here from the definition. -/
theorem earlyPrevalence_zero (b γ S₀ I₀ : ℝ) : earlyPrevalence b γ S₀ I₀ 0 = I₀ := by
  simp [earlyPrevalence]

/-- **The early-phase prevalence solves the linearized equation.** For all real `b`, `γ`, `S₀`,
`I₀` and `t`, the function `earlyPrevalence b γ S₀ I₀` has derivative
`(b S₀ - γ) earlyPrevalence b γ S₀ I₀ t` at `t`.

Source: derived here by differentiating the definition. -/
theorem hasDerivAt_earlyPrevalence (b γ S₀ I₀ t : ℝ) :
    HasDerivAt (earlyPrevalence b γ S₀ I₀) ((b * S₀ - γ) * earlyPrevalence b γ S₀ I₀ t) t := by
  have h := (((hasDerivAt_id t).const_mul (b * S₀ - γ)).exp).const_mul I₀
  unfold earlyPrevalence
  convert h using 1
  · ext s
    simp
  · simp only [id, mul_one]
    ring

-- Item 1: for the contact rate `β + α z`, the expectation of the early-phase prevalence is
-- `I₀ e^{(β S₀ - γ) t} mgf z P (α S₀ t)`, for any measure `P`.
private theorem integral_earlyPrevalence_contact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Ω → ℝ) (β α γ S₀ I₀ t : ℝ) :
    ∫ ω, earlyPrevalence (β + α * z ω) γ S₀ I₀ t ∂P =
      I₀ * exp ((β * S₀ - γ) * t) * mgf z P (α * S₀ * t) := by
  have h : ∀ ω, earlyPrevalence (β + α * z ω) γ S₀ I₀ t =
      I₀ * exp ((β * S₀ - γ) * t) * exp (α * S₀ * t * z ω) := fun ω => by
    rw [earlyPrevalence, mul_assoc, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul]
  rfl

-- Item 1 in `[0, ∞]`: for `I₀ ≥ 0`, the expectation of the early-phase prevalence, as a lower
-- Lebesgue integral, is `I₀ e^{(β S₀ - γ) t}` times the expectation of `e^{α z S₀ t}` in `[0, ∞]`.
private theorem lintegral_earlyPrevalence_contact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Ω → ℝ) (β α γ S₀ : ℝ) {I₀ : ℝ} (hI₀ : 0 ≤ I₀) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (earlyPrevalence (β + α * z ω) γ S₀ I₀ t) ∂P =
      ENNReal.ofReal (I₀ * exp ((β * S₀ - γ) * t)) *
        ∫⁻ ω, ENNReal.ofReal (exp (α * S₀ * t * z ω)) ∂P := by
  have h : ∀ ω, ENNReal.ofReal (earlyPrevalence (β + α * z ω) γ S₀ I₀ t) =
      ENNReal.ofReal (I₀ * exp ((β * S₀ - γ) * t)) *
        ENNReal.ofReal (exp (α * S₀ * t * z ω)) := fun ω => by
    rw [← ENNReal.ofReal_mul (mul_nonneg hI₀ (exp_pos _).le), earlyPrevalence, mul_assoc,
      ← exp_add]
    ring_nf
  simp_rw [h]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

-- Item 2: if `α > 0`, `S₀ > 0` and `z` is integrable with mean `0` and not almost surely
-- constant, then for `t > 0` the expectation of `e^{α z S₀ t}` in `[0, ∞]` exceeds `1`.
private theorem one_lt_lintegral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Ω → ℝ} {α S₀ t : ℝ} (hα : 0 < α) (hS₀ : 0 < S₀)
    (hz : Integrable z P) (hz0 : ∫ ω, z ω ∂P = 0) (hnc : ¬∃ c, z =ᵐ[P] fun _ => c) (ht : 0 < t) :
    1 < ∫⁻ ω, ENNReal.ofReal (exp (α * S₀ * t * z ω)) ∂P := by
  have h := ofReal_exp_mul_integral_lt_lintegral (t := α * S₀ * t) (by positivity) hz hnc
  rwa [hz0, mul_zero, exp_zero, ENNReal.ofReal_one] at h

-- Item 2, real form: under the same hypotheses, if `e^{α z S₀ t}` is integrable, then
-- `1 < mgf z P (α S₀ t)`.
private theorem one_lt_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → ℝ} {α S₀ t : ℝ} (hα : 0 < α) (hS₀ : 0 < S₀) (hz : Integrable z P)
    (hz0 : ∫ ω, z ω ∂P = 0) (hnc : ¬∃ c, z =ᵐ[P] fun _ => c) (ht : 0 < t)
    (hexp : Integrable (fun ω => exp (α * S₀ * t * z ω)) P) :
    1 < mgf z P (α * S₀ * t) := by
  have h := exp_mul_integral_lt_mgf (t := α * S₀ * t) (by positivity) hz hexp hnc
  rwa [hz0, mul_zero, exp_zero] at h

-- Item 3: for the contact rate `β` and the initial prevalence `I₀ + μ z`, with `z` integrable,
-- the expectation of the early-phase prevalence is `(I₀ + μ E[z]) e^{(β S₀ - γ) t}`.
private theorem integral_earlyPrevalence_initial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Ω → ℝ} (hz : Integrable z P) (β γ S₀ I₀ μ t : ℝ) :
    ∫ ω, earlyPrevalence β γ S₀ (I₀ + μ * z ω) t ∂P =
      (I₀ + μ * ∫ ω, z ω ∂P) * exp ((β * S₀ - γ) * t) := by
  simp only [earlyPrevalence]
  rw [integral_mul_const, integral_add (integrable_const _) (hz.const_mul μ), integral_const,
    integral_const_mul]
  simp

section Expected

variable {ι : Type*} [Fintype ι] {p b g : ι → ℝ} {N : ℝ} {S I R : ι → ℝ → ℝ}

-- Item 4: let `(S_k, I_k, R_k)` solve the SIR model with rates `b_k`, `g_k` and population size
-- `N`, for every `k`, and let `p_k` be real weights. At a time `t ≥ 0` with
-- `S̄(t) = ∑ p_k S_k(t) ≠ 0`, the weighted means and the subclasses `p_k I_k` satisfy the
-- multi-compartment system with rates `β̃_k = S_k(t) b_k / S̄(t)` and `g_k`.
private theorem hasDerivAt_expected (h : ∀ k, SIR.IsSolution (b k) (g k) N (S k) (I k) (R k))
    {t : ℝ} (ht : 0 ≤ t) (hS : ∑ k, p k * S k t ≠ 0) :
    HasDerivAt (fun s => ∑ k, p k * S k s)
        (-((∑ k, p k * S k t) *
          (∑ k, S k t * b k / (∑ j, p j * S j t) * (p k * I k t)) / N)) t ∧
      HasDerivAt (fun s => ∑ k, p k * I k s)
        ((∑ k, p k * S k t) * (∑ k, S k t * b k / (∑ j, p j * S j t) * (p k * I k t)) / N -
          ∑ k, g k * (p k * I k t)) t ∧
      HasDerivAt (fun s => ∑ k, p k * R k s) (∑ k, g k * (p k * I k t)) t ∧
      ∀ k, HasDerivAt (fun s => p k * I k s)
        ((∑ j, p j * S j t) * (S k t * b k / (∑ j, p j * S j t)) * (p k * I k t) / N -
          g k * (p k * I k t)) t := by
  set Sb := ∑ k, p k * S k t with hSb
  have key : Sb * (∑ k, S k t * b k / Sb * (p k * I k t)) =
      ∑ k, p k * (b k * S k t * I k t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · have hd := HasDerivAt.sum (u := Finset.univ) (A := fun k s => p k * S k s)
      fun k _ => ((h k).hasDerivAt_susceptible t ht).const_mul (p k)
    convert hd using 1
    · ext s
      simp
    · rw [key, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  · have hd := HasDerivAt.sum (u := Finset.univ) (A := fun k s => p k * I k s)
      fun k _ => ((h k).hasDerivAt_infected t ht).const_mul (p k)
    convert hd using 1
    · ext s
      simp
    · rw [key, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  · have hd := HasDerivAt.sum (u := Finset.univ) (A := fun k s => p k * R k s)
      fun k _ => ((h k).hasDerivAt_removed t ht).const_mul (p k)
    convert hd using 1
    · ext s
      simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  · convert ((h k).hasDerivAt_infected t ht).const_mul (p k) using 1
    field_simp

end Expected

-- Item 4 for two realizations: with `I_d = p₁ I₁` and `I_u = p₂ I₂`, at a time `t ≥ 0` with
-- `S̄(t) = p₁ S₁(t) + p₂ S₂(t) ≠ 0`, `(S̄, I_d, I_u, R̄)` satisfies the detected/undetected system
-- with rates `β̃_i = S_i(t) b_i / S̄(t)` and `g_i`.
private theorem hasDerivAt_expected_two {p₁ p₂ b₁ b₂ g₁ g₂ N : ℝ} {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ}
    (h₁ : SIR.IsSolution b₁ g₁ N S₁ I₁ R₁) (h₂ : SIR.IsSolution b₂ g₂ N S₂ I₂ R₂) {t : ℝ}
    (ht : 0 ≤ t) (hS : p₁ * S₁ t + p₂ * S₂ t ≠ 0) :
    HasDerivAt (fun s => p₁ * S₁ s + p₂ * S₂ s)
        (-((p₁ * S₁ t + p₂ * S₂ t) *
          (S₁ t * b₁ / (p₁ * S₁ t + p₂ * S₂ t) * (p₁ * I₁ t) +
            S₂ t * b₂ / (p₁ * S₁ t + p₂ * S₂ t) * (p₂ * I₂ t)) / N)) t ∧
      HasDerivAt (fun s => p₁ * I₁ s)
        ((p₁ * S₁ t + p₂ * S₂ t) * (S₁ t * b₁ / (p₁ * S₁ t + p₂ * S₂ t)) * (p₁ * I₁ t) / N -
          g₁ * (p₁ * I₁ t)) t ∧
      HasDerivAt (fun s => p₂ * I₂ s)
        ((p₁ * S₁ t + p₂ * S₂ t) * (S₂ t * b₂ / (p₁ * S₁ t + p₂ * S₂ t)) * (p₂ * I₂ t) / N -
          g₂ * (p₂ * I₂ t)) t ∧
      HasDerivAt (fun s => p₁ * R₁ s + p₂ * R₂ s) (g₁ * (p₁ * I₁ t) + g₂ * (p₂ * I₂ t)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ((h₁.hasDerivAt_susceptible t ht).const_mul p₁).add
      ((h₂.hasDerivAt_susceptible t ht).const_mul p₂) using 1
    field_simp
    ring
  · convert (h₁.hasDerivAt_infected t ht).const_mul p₁ using 1
    field_simp
  · convert (h₂.hasDerivAt_infected t ht).const_mul p₂ using 1
    field_simp
  · convert ((h₁.hasDerivAt_removed t ht).const_mul p₁).add
      ((h₂.hasDerivAt_removed t ht).const_mul p₂) using 1
    ring

/-- **Positive mean susceptible fraction.** Let `ι` be a finite type, and for every `k : ι` let
`(S_k, I_k, R_k)` solve `SIR.IsSolution (b k) (g k) N`. If the weights `p_k` are nonnegative with
`∑ p_k = 1` and `S_k(0) > 0` for every `k`, then `∑ p_k S_k(t) > 0` for every `t ≥ 0`.

Source: derived here from `MathlibExt.Biology.Epidemiology.SIR.IsSolution.susceptible_pos_iff`. -/
theorem sum_mul_susceptible_pos {ι : Type*} [Fintype ι] {p b g : ι → ℝ} {N : ℝ}
    {S I R : ι → ℝ → ℝ} (h : ∀ k, SIR.IsSolution (b k) (g k) N (S k) (I k) (R k))
    (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (hS0 : ∀ k, 0 < S k 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < ∑ k, p k * S k t := by
  have hSt : ∀ k, 0 < S k t := fun k => ((h k).susceptible_pos_iff ht).2 (hS0 k)
  obtain ⟨k, hk⟩ : ∃ k, 0 < p k := by
    by_contra hne
    push Not at hne
    have : ∑ k, p k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hne k) (hp k)
    rw [hp1] at this
    exact one_ne_zero this
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hSt j).le)
    ⟨k, Finset.mem_univ k, mul_pos hk (hSt k)⟩

/-- **Expected SIR dynamics with uncertain inputs.** Let `P` be a probability measure on `Ω`, `z`
a real random variable and `β`, `α`, `γ`, `S₀`, `I₀` real numbers, and write
`W(t) = mgf z P (α S₀ t)`, the expectation of `e^{α z S₀ t}`. Expectations are Bochner integrals,
by the convention that the expectation of a non-integrable random variable is `0`, unless they are
said to be taken in `[0, ∞]`. Then:

1. for every `t`, the expectation of `earlyPrevalence (β + α z) γ S₀ I₀ t` is
   `I₀ e^{(β S₀ - γ) t} W(t)`, and, if `I₀ ≥ 0`, its expectation taken in `[0, ∞]` is
   `I₀ e^{(β S₀ - γ) t}` times the expectation of `e^{α z S₀ t}` taken in `[0, ∞]` (lower
   Lebesgue integrals of `ENNReal.ofReal` of the two functions);
2. if `α > 0`, `S₀ > 0`, `z` is integrable with `∫ z = 0` and `z` is not almost surely equal to a
   constant, then for every `t > 0` the expectation of `e^{α z S₀ t}` taken in `[0, ∞]`, the
   lower Lebesgue integral of `ENNReal.ofReal (exp (α S₀ t z))`, is larger than `1`, and
   `1 < W(t)` when `e^{α z S₀ t}` is integrable; and if `z` is uniform on `[-1, 1]`, then
   `W(t) = sinh (α S₀ t) / (α S₀ t)` for every `t` with `α S₀ t ≠ 0`;
3. if `z` is integrable, then for all real `μ` and `t` the expectation of
   `earlyPrevalence β γ S₀ (I₀ + μ z) t` is `(I₀ + μ ∫ z) e^{(β S₀ - γ) t}`;
4. for every finite type `ι`, real weights `p_k`, rates `b_k`, `g_k`, population size `N` and
   solutions `(S_k, I_k, R_k)` of `SIR.IsSolution (b k) (g k) N`, at every time `t ≥ 0` with
   `S̄(t) = ∑ p_k S_k(t) ≠ 0`, and with `β̃_k = S_k(t) b_k / S̄(t)` and `J_k = p_k I_k`, the
   derivatives of `S̄`, `Ī = ∑ p_k I_k`, `R̄ = ∑ p_k R_k` and `J_k` at `t` are
   `-S̄(t) ∑ β̃_k J_k(t) / N`, `S̄(t) ∑ β̃_k J_k(t) / N - ∑ g_k J_k(t)`, `∑ g_k J_k(t)` and
   `S̄(t) β̃_k J_k(t) / N - g_k J_k(t)`; for two solutions, with `I_d = p₁ I₁`, `I_u = p₂ I₂` and
   `S̄ = p₁ S₁ + p₂ S₂ ≠ 0` at `t`, the derivatives of `S̄`, `I_d`, `I_u` and
   `R̄ = p₁ R₁ + p₂ R₂` at `t` are `-S̄ (β̃₁ I_d + β̃₂ I_u) / N`, `S̄ β̃₁ I_d / N - g₁ I_d`,
   `S̄ β̃₂ I_u / N - g₂ I_u` and `g₁ I_d + g₂ I_u`.

The source's version: `z` has a probability density `p(z)`, the contact rate is `β + α z` with
`α > 0`, and the initial prevalence is `I₀ + μ z` with `μ > 0`; in Remark 1, the random input
takes finitely many values `z_k` with probabilities `p_k`, `S_k`, `I_k`, `β_k`, `γ_k` are the
realizations at `z_k`, and the model is (21), `S' = -β(z) S I`, `I' = β(z) S I - γ(z) I`,
`R' = γ(z) I`, the case `N = 1` of `SIR.IsSolution`.

Source: G. Albi, L. Pareschi and M. Zanella, "Control with uncertain data of socially structured
compartmental epidemic models", J. Math. Biol. 82 (2021), article 63 (the published version, read
in its open-access full text on Europe PMC, which has no page numbers), subsection "Socially
structured models with uncertain inputs": model (18) with its early-phase solution and Eq. (19)
for item 1; the uniform case and the remark that, for `z` with zero mean, Jensen's inequality gives
`W(t) > 1` for `t > 0`, for item 2 (the source attributes this observation to Roberts (2013));
Eq. (20) for item 3; and Remark 1 for item 4, with Eq. (22) for the equations of `S̄`, `Ī` and
`R̄` and Eq. (23) for the system of two realizations. Derived here: the proofs, the forms of items
1 and 2 with expectations in `[0, ∞]`, item 4 for arbitrary real weights and population size, and
its equations for the subclasses `J_k` of any number of realizations. -/
theorem expected_sir_with_uncertain_inputs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (z : Ω → ℝ) (β α γ S₀ I₀ : ℝ) :
    ((∀ t, ∫ ω, earlyPrevalence (β + α * z ω) γ S₀ I₀ t ∂P =
        I₀ * exp ((β * S₀ - γ) * t) * mgf z P (α * S₀ * t)) ∧
      (0 ≤ I₀ → ∀ t, ∫⁻ ω, ENNReal.ofReal (earlyPrevalence (β + α * z ω) γ S₀ I₀ t) ∂P =
        ENNReal.ofReal (I₀ * exp ((β * S₀ - γ) * t)) *
          ∫⁻ ω, ENNReal.ofReal (exp (α * S₀ * t * z ω)) ∂P)) ∧
    ((0 < α → 0 < S₀ → Integrable z P → ∫ ω, z ω ∂P = 0 → (¬∃ c, z =ᵐ[P] fun _ => c) →
        ∀ t, 0 < t → 1 < ∫⁻ ω, ENNReal.ofReal (exp (α * S₀ * t * z ω)) ∂P ∧
          (Integrable (fun ω => exp (α * S₀ * t * z ω)) P → 1 < mgf z P (α * S₀ * t))) ∧
      (pdf.IsUniform z (Icc (-1) 1) P → ∀ t, α * S₀ * t ≠ 0 →
        mgf z P (α * S₀ * t) = sinh (α * S₀ * t) / (α * S₀ * t))) ∧
    (Integrable z P → ∀ μ t, ∫ ω, earlyPrevalence β γ S₀ (I₀ + μ * z ω) t ∂P =
      (I₀ + μ * ∫ ω, z ω ∂P) * exp ((β * S₀ - γ) * t)) ∧
    ((∀ (ι : Type) [Fintype ι] (p b g : ι → ℝ) (N : ℝ) (S I R : ι → ℝ → ℝ),
        (∀ k, SIR.IsSolution (b k) (g k) N (S k) (I k) (R k)) →
        ∀ t, 0 ≤ t → ∑ k, p k * S k t ≠ 0 →
        HasDerivAt (fun s => ∑ k, p k * S k s)
            (-((∑ k, p k * S k t) *
              (∑ k, S k t * b k / (∑ j, p j * S j t) * (p k * I k t)) / N)) t ∧
          HasDerivAt (fun s => ∑ k, p k * I k s)
            ((∑ k, p k * S k t) * (∑ k, S k t * b k / (∑ j, p j * S j t) * (p k * I k t)) / N -
              ∑ k, g k * (p k * I k t)) t ∧
          HasDerivAt (fun s => ∑ k, p k * R k s) (∑ k, g k * (p k * I k t)) t ∧
          ∀ k, HasDerivAt (fun s => p k * I k s)
            ((∑ j, p j * S j t) * (S k t * b k / (∑ j, p j * S j t)) * (p k * I k t) / N -
              g k * (p k * I k t)) t) ∧
      ∀ (p₁ p₂ b₁ b₂ g₁ g₂ N : ℝ) (S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ),
        SIR.IsSolution b₁ g₁ N S₁ I₁ R₁ → SIR.IsSolution b₂ g₂ N S₂ I₂ R₂ →
        ∀ t, 0 ≤ t → p₁ * S₁ t + p₂ * S₂ t ≠ 0 →
        HasDerivAt (fun s => p₁ * S₁ s + p₂ * S₂ s)
            (-((p₁ * S₁ t + p₂ * S₂ t) *
              (S₁ t * b₁ / (p₁ * S₁ t + p₂ * S₂ t) * (p₁ * I₁ t) +
                S₂ t * b₂ / (p₁ * S₁ t + p₂ * S₂ t) * (p₂ * I₂ t)) / N)) t ∧
          HasDerivAt (fun s => p₁ * I₁ s)
            ((p₁ * S₁ t + p₂ * S₂ t) * (S₁ t * b₁ / (p₁ * S₁ t + p₂ * S₂ t)) * (p₁ * I₁ t) / N -
              g₁ * (p₁ * I₁ t)) t ∧
          HasDerivAt (fun s => p₂ * I₂ s)
            ((p₁ * S₁ t + p₂ * S₂ t) * (S₂ t * b₂ / (p₁ * S₁ t + p₂ * S₂ t)) * (p₂ * I₂ t) / N -
              g₂ * (p₂ * I₂ t)) t ∧
          HasDerivAt (fun s => p₁ * R₁ s + p₂ * R₂ s)
            (g₁ * (p₁ * I₁ t) + g₂ * (p₂ * I₂ t)) t) :=
  ⟨⟨integral_earlyPrevalence_contact P z β α γ S₀ I₀,
      fun hI₀ => lintegral_earlyPrevalence_contact P z β α γ S₀ hI₀⟩,
    ⟨fun hα hS₀ hz hz0 hnc _ ht => ⟨one_lt_lintegral_exp hα hS₀ hz hz0 hnc ht,
      one_lt_mgf hα hS₀ hz hz0 hnc ht⟩,
      fun hu _ hc => pdf.IsUniform.mgf_of_Icc_neg_one_one hu hc⟩,
    fun hz μ t => integral_earlyPrevalence_initial hz β γ S₀ I₀ μ t,
    ⟨fun _ _ _ _ _ _ _ _ _ h _ ht hS => hasDerivAt_expected h ht hS,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ _ ht hS => hasDerivAt_expected_two h₁ h₂ ht hS⟩⟩

end Domains.Biology.Epidemiology.UncertainInputSIR
