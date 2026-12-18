/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Phase equations of the two-amplitude Josephson junction model

Two amplitudes $\psi_1, \psi_2$ coupled through a weak link with real coupling $K$ obey
$i\hbar\psi_1' = U_1\psi_1 + K\psi_2$ and $i\hbar\psi_2' = U_2\psi_2 + K\psi_1$. Write
$\psi_j = \sqrt{\rho_j}\,e^{i\theta_j}$ with positive densities $\rho_j$ and real phases
$\theta_j$, all differentiable on an interval, and let $\hbar \ne 0$. Then the two complex
equations are equivalent to four real equations for the derivatives of the densities and the
phases. Under these equations the total density $\rho_1 + \rho_2$ is constant on the interval,
and the phase difference $\delta = \theta_2 - \theta_1$ has derivative $(U_1 - U_2)/\hbar$ at
every time where the two densities agree.

## Main results

- `two_amplitude_phase_equations`: the equivalence and its consequences, for $\hbar \ne 0$,
  arbitrary $U_1, U_2$, and positive densities and phases differentiable within the interval.
- `WantedExt.Physics.josephson_phase_equations`: the same statement for $\hbar > 0$, continuous
  $U_1, U_2$, and positive densities and phases continuously differentiable on the interval.

## Implementation notes

- All derivatives are taken within the interval $I$ (`derivWithin`). At a point of $I$ where $I$
  has the unique differentiability property, the product and chain rules give
  $\psi_j' = e^{i\theta_j}\bigl(\rho_j'/(2\sqrt{\rho_j}) + i\sqrt{\rho_j}\,\theta_j'\bigr)$.
  At any other point every derivative within $I$ is $0$, and the same formula holds; for an
  interval this happens only when $I$ is a single point.
- Dividing an amplitude equation by $e^{i\theta_j} \ne 0$ and comparing imaginary and real parts
  gives the equations for $\rho_j'$ and $\theta_j'$. Each step can be reversed because
  $\hbar \ne 0$ and $\rho_j > 0$.
- The total density is constant because it is differentiable within the convex set $I$ with
  derivative $0$ there.
- `WantedExt.Physics.josephson_phase_equations` keeps the name, statement and docstring of its
  wanted statement. Its proof uses neither the continuity of $U_1$ and $U_2$ nor the continuity of
  the derivatives, and it uses $\hbar > 0$ only through $\hbar \ne 0$.
-/

public section

open Set Complex

namespace Domains.Physics.QuantumMechanics.JosephsonPhaseEquations

-- The derivative of the polar form `√ρ e^{iθ}` within a set of `ℝ`, at a point where `ρ > 0`
-- and `ρ`, `θ` are differentiable within the set.
private theorem derivWithin_sqrt_mul_exp {s : Set ℝ} {t : ℝ} {ρ θ : ℝ → ℝ}
    (hρ : DifferentiableWithinAt ℝ ρ s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hpos : 0 < ρ t) :
    derivWithin (fun x => (↑(Real.sqrt (ρ x)) : ℂ) * exp (↑(θ x) * Complex.I)) s t =
      exp (↑(θ t) * Complex.I) * (↑(derivWithin ρ s t / (2 * Real.sqrt (ρ t))) +
        ↑(Real.sqrt (ρ t) * derivWithin θ s t) * Complex.I) := by
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · have h₁ := (hρ.hasDerivWithinAt.sqrt hpos.ne').ofReal_comp
    have h₂ := (hθ.hasDerivWithinAt.ofReal_comp.mul_const Complex.I).cexp
    rw [(h₁.fun_mul h₂).derivWithin hu]
    push_cast
    ring
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

-- One amplitude equation, with the derivative in polar form, is equivalent to the equations for
-- the derivatives `a` of the density and `b` of the phase.
private theorem amplitude_equation_iff {ħ K U ρ ρ' θ θ' a b : ℝ} (hħ : ħ ≠ 0) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') :
    Complex.I * ↑ħ * (exp (↑θ * Complex.I) * (↑(a / (2 * Real.sqrt ρ)) +
        ↑(Real.sqrt ρ * b) * Complex.I)) =
        ↑U * (↑(Real.sqrt ρ) * exp (↑θ * Complex.I)) +
          ↑K * (↑(Real.sqrt ρ') * exp (↑θ' * Complex.I)) ↔
      a = 2 * K / ħ * Real.sqrt (ρ * ρ') * Real.sin (θ' - θ) ∧
        b = -U / ħ - K / ħ * Real.sqrt (ρ' / ρ) * Real.cos (θ' - θ) := by
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hE : exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have he : exp (↑θ' * Complex.I) =
      exp (↑θ * Complex.I) * (↑(Real.cos (θ' - θ)) + ↑(Real.sin (θ' - θ)) * Complex.I) := by
    rw [← exp_ofReal_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hl : Complex.I * ↑ħ * (exp (↑θ * Complex.I) * (↑(a / (2 * Real.sqrt ρ)) +
      ↑(Real.sqrt ρ * b) * Complex.I)) =
      exp (↑θ * Complex.I) * (↑(-(ħ * (Real.sqrt ρ * b))) +
        ↑(ħ * (a / (2 * Real.sqrt ρ))) * Complex.I) := by
    push_cast
    linear_combination (exp (↑θ * Complex.I) * ↑ħ * (↑(Real.sqrt ρ) * ↑b)) * Complex.I_sq
  have hr : ↑U * (↑(Real.sqrt ρ) * exp (↑θ * Complex.I)) +
      ↑K * (↑(Real.sqrt ρ') * exp (↑θ' * Complex.I)) =
      exp (↑θ * Complex.I) * (↑(U * Real.sqrt ρ + K * Real.sqrt ρ' * Real.cos (θ' - θ)) +
        ↑(K * Real.sqrt ρ' * Real.sin (θ' - θ)) * Complex.I) := by
    rw [he]
    push_cast
    ring
  rw [hl, hr, mul_right_inj' hE, Complex.ext_iff]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]
  rw [Real.sqrt_mul hρ.le, Real.sqrt_div' _ hρ.le, and_comm]
  apply and_congr
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]
      field_simp
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]
      field_simp
      ring

/-- **Density–phase form of the two-amplitude Josephson equations.** Let $\hbar \ne 0$ and $K$
be real numbers, and let $I \subseteq \mathbb{R}$ be an interval, that is a set that contains
every point between two of its points; $I$ may be empty or a single point. Let
$U_1, U_2, \rho_1, \rho_2, \theta_1, \theta_2 : \mathbb{R} \to \mathbb{R}$, where $U_1$ and $U_2$
are arbitrary, $\rho_1, \rho_2, \theta_1, \theta_2$ are differentiable within $I$ at every point
of $I$, and $\rho_1, \rho_2 > 0$ on $I$. With $i$ the imaginary unit, put
$\psi_j(t) = \sqrt{\rho_j(t)}\,e^{i\theta_j(t)}$ for $j = 1, 2$ and
$\delta(t) = \theta_2(t) - \theta_1(t)$, and write $f'$ for the derivative of a function $f$
within $I$: it is one-sided at an endpoint of $I$ that belongs to $I$, and it is $0$ when $I$ is
a single point.

Then $i\hbar\psi_1' = U_1\psi_1 + K\psi_2$ and $i\hbar\psi_2' = U_2\psi_2 + K\psi_1$ hold at
every point of $I$ if and only if, at every point of $I$,
$\rho_1' = \frac{2K}{\hbar}\sqrt{\rho_1\rho_2}\,\sin\delta$,
$\rho_2' = -\frac{2K}{\hbar}\sqrt{\rho_1\rho_2}\,\sin\delta$,
$\theta_1' = -\frac{U_1}{\hbar} - \frac{K}{\hbar}\sqrt{\rho_2/\rho_1}\,\cos\delta$ and
$\theta_2' = -\frac{U_2}{\hbar} - \frac{K}{\hbar}\sqrt{\rho_1/\rho_2}\,\cos\delta$.

When these four equations hold at every point of $I$, $\rho_1 + \rho_2$ is constant on $I$; at
every point of $I$,
$\delta' = \frac{U_1 - U_2}{\hbar} +
\frac{K}{\hbar}\bigl(\sqrt{\rho_2/\rho_1} - \sqrt{\rho_1/\rho_2}\bigr)\cos\delta$; and
$\delta' = (U_1 - U_2)/\hbar$ at every point of $I$ where $\rho_1 = \rho_2$.

Source: derived here. -/
theorem two_amplitude_phase_equations {ħ K : ℝ} (hħ : ħ ≠ 0) (I : Set ℝ)
    (hI : I.OrdConnected) (U₁ U₂ ρ₁ ρ₂ θ₁ θ₂ : ℝ → ℝ)
    (hρ₁ : DifferentiableOn ℝ ρ₁ I) (hρ₂ : DifferentiableOn ℝ ρ₂ I)
    (hθ₁ : DifferentiableOn ℝ θ₁ I) (hθ₂ : DifferentiableOn ℝ θ₂ I)
    (hpos₁ : ∀ t ∈ I, 0 < ρ₁ t) (hpos₂ : ∀ t ∈ I, 0 < ρ₂ t) :
    let ψ₁ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₁ t)) * exp (↑(θ₁ t) * Complex.I)
    let ψ₂ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₂ t)) * exp (↑(θ₂ t) * Complex.I)
    let δ : ℝ → ℝ := fun t => θ₂ t - θ₁ t
    ((∀ t ∈ I, Complex.I * ↑ħ * derivWithin ψ₁ I t = ↑(U₁ t) * ψ₁ t + ↑K * ψ₂ t ∧
        Complex.I * ↑ħ * derivWithin ψ₂ I t = ↑(U₂ t) * ψ₂ t + ↑K * ψ₁ t) ↔
      ∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) ∧
    ((∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) →
      (∃ c : ℝ, ∀ t ∈ I, ρ₁ t + ρ₂ t = c) ∧
      ∀ t ∈ I, derivWithin δ I t = (U₁ t - U₂ t) / ħ +
          K / ħ * (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (δ t) ∧
        (ρ₁ t = ρ₂ t → derivWithin δ I t = (U₁ t - U₂ t) / ħ)) := by
  intro ψ₁ ψ₂ δ
  refine ⟨forall₂_congr fun t ht => ?_, fun h => ⟨?_, fun t ht => ?_⟩⟩
  · simp only [ψ₁, ψ₂, δ]
    rw [derivWithin_sqrt_mul_exp (hρ₁ t ht) (hθ₁ t ht) (hpos₁ t ht),
      derivWithin_sqrt_mul_exp (hρ₂ t ht) (hθ₂ t ht) (hpos₂ t ht),
      amplitude_equation_iff hħ (hpos₁ t ht) (hpos₂ t ht),
      amplitude_equation_iff hħ (hpos₂ t ht) (hpos₁ t ht),
      show θ₁ t - θ₂ t = -(θ₂ t - θ₁ t) by ring, Real.sin_neg, Real.cos_neg,
      mul_comm (ρ₂ t) (ρ₁ t), mul_neg]
    tauto
  · rcases I.eq_empty_or_nonempty with hIe | ⟨t₀, ht₀⟩
    · exact ⟨0, by simp [hIe]⟩
    · refine ⟨ρ₁ t₀ + ρ₂ t₀, fun t ht => ?_⟩
      have h₀ : ∀ x ∈ I, fderivWithin ℝ (fun y => ρ₁ y + ρ₂ y) I x = 0 := by
        intro x hx
        rw [← toSpanSingleton_derivWithin, derivWithin_fun_add (hρ₁ x hx) (hρ₂ x hx),
          (h x hx).1, (h x hx).2.1, add_neg_cancel, ContinuousLinearMap.toSpanSingleton_zero]
      exact hI.convex.is_const_of_fderivWithin_eq_zero (hρ₁.add hρ₂) h₀ ht ht₀
  · obtain ⟨-, -, h₁, h₂⟩ := h t ht
    have hδ : derivWithin δ I t = (U₁ t - U₂ t) / ħ +
        K / ħ * (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (δ t) := by
      rw [show derivWithin δ I t = derivWithin θ₂ I t - derivWithin θ₁ I t from
        derivWithin_fun_sub (hθ₂ t ht) (hθ₁ t ht), h₁, h₂]
      ring
    refine ⟨hδ, fun heq => ?_⟩
    rw [hδ, heq, sub_self, mul_zero, zero_mul, add_zero]

end Domains.Physics.QuantumMechanics.JosephsonPhaseEquations

namespace WantedExt.Physics

-- The continuity of `U₁` and `U₂` is not used:
-- `Domains.Physics.QuantumMechanics.JosephsonPhaseEquations.two_amplitude_phase_equations`
-- states the result without it.
set_option linter.unusedVariables false in
/-- Let `ħ > 0`, `K : ℝ`, let `I` be an interval of `ℝ`, and let
`U₁, U₂ : ℝ → ℝ` be continuous on `I`. Let `ρ₁, ρ₂` be positive on `I` and `θ₁, θ₂` be real,
all continuously differentiable on `I` (derivatives within `I`), and put
`ψⱼ t = √(ρⱼ t) * exp (i * θⱼ t)` and `δ t = θ₂ t - θ₁ t`. Then, on `I`,
`i ħ ψ₁' = U₁ ψ₁ + K ψ₂` and `i ħ ψ₂' = U₂ ψ₂ + K ψ₁` hold if and only if, on `I`,
`ρ₁' = (2 K / ħ) √(ρ₁ ρ₂) sin δ`, `ρ₂' = -(2 K / ħ) √(ρ₁ ρ₂) sin δ`,
`θ₁' = -U₁ / ħ - (K / ħ) √(ρ₂ / ρ₁) cos δ` and
`θ₂' = -U₂ / ħ - (K / ħ) √(ρ₁ / ρ₂) cos δ`. In that case `ρ₁ + ρ₂` is constant on `I`, and
`δ' = (U₁ - U₂) / ħ + (K / ħ) (√(ρ₂ / ρ₁) - √(ρ₁ / ρ₂)) cos δ`, so `δ' = (U₁ - U₂) / ħ` wherever
`ρ₁ = ρ₂`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 21-9: the coupled amplitude equations with general `U₁, U₂`, which
precede Eq. (21.40), and Eqs. (21.42) and (21.43), which print them with `U₁ = -U₂`. -/
@[nolint unusedArguments]
public theorem josephson_phase_equations {ħ K : ℝ} (hħ : 0 < ħ) (I : Set ℝ)
    (hI : I.OrdConnected) (U₁ U₂ : ℝ → ℝ)
    (hU₁ : ContinuousOn U₁ I) (hU₂ : ContinuousOn U₂ I) (ρ₁ ρ₂ θ₁ θ₂ : ℝ → ℝ)
    (hρ₁ : ContDiffOn ℝ 1 ρ₁ I) (hρ₂ : ContDiffOn ℝ 1 ρ₂ I) (hθ₁ : ContDiffOn ℝ 1 θ₁ I)
    (hθ₂ : ContDiffOn ℝ 1 θ₂ I) (hpos₁ : ∀ t ∈ I, 0 < ρ₁ t) (hpos₂ : ∀ t ∈ I, 0 < ρ₂ t) :
    let ψ₁ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₁ t)) * exp (↑(θ₁ t) * Complex.I)
    let ψ₂ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₂ t)) * exp (↑(θ₂ t) * Complex.I)
    let δ : ℝ → ℝ := fun t => θ₂ t - θ₁ t
    ((∀ t ∈ I, Complex.I * ↑ħ * derivWithin ψ₁ I t = ↑(U₁ t) * ψ₁ t + ↑K * ψ₂ t ∧
        Complex.I * ↑ħ * derivWithin ψ₂ I t = ↑(U₂ t) * ψ₂ t + ↑K * ψ₁ t) ↔
      ∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) ∧
    ((∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) →
      (∃ c : ℝ, ∀ t ∈ I, ρ₁ t + ρ₂ t = c) ∧
      ∀ t ∈ I, derivWithin δ I t = (U₁ t - U₂ t) / ħ +
          K / ħ * (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (δ t) ∧
        (ρ₁ t = ρ₂ t → derivWithin δ I t = (U₁ t - U₂ t) / ħ)) :=
  Domains.Physics.QuantumMechanics.JosephsonPhaseEquations.two_amplitude_phase_equations hħ.ne' I
    hI U₁ U₂ ρ₁ ρ₂ θ₁ θ₂ hρ₁.differentiableOn_one hρ₂.differentiableOn_one
    hθ₁.differentiableOn_one hθ₂.differentiableOn_one hpos₁ hpos₂

end WantedExt.Physics
