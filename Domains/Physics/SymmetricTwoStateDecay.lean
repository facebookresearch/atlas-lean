/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Oscillation probability in a symmetric two-state decay model

A two-state system whose amplitudes `c : ℝ → Fin 2 → ℂ` obey `c' = κ • (H *ᵥ c)` for the matrix
`H = !![M, Δ; Δ, M]` with equal diagonal entries and equal off-diagonal entries decouples in the
sum `c 0 + c 1` and the difference `c 0 - c 1`, which solve scalar linear equations with the
eigenvalues `M + Δ` and `M - Δ` of `H`. A scalar solution of `u' = a u` with `u 0 = 1` is
`u t = exp (a t)`, since `u t * exp (-(a t))` has derivative zero.

## Main results

* `symmetricTwoState_amplitudes`: both amplitudes of the solution with `c 0 = ![1, 0]`, for any
  complex `κ`, `M` and `Δ`.
* `symmetricTwoState_decay_amplitudes`: with `κ = -(i / ħ)` and the eigenvalues written
  `E - (i / 2) ħ Γ`, the squared amplitudes are two decaying exponentials and an interference term
  oscillating at the energy difference.

## References

* ATLAS roadmap, *Oscillation probability in a symmetric two-state decay model*.
-/

@[expose] public section

open Matrix Complex

namespace WantedExt.Physics

-- A scalar solution of `u' = a u` with `u 0 = 1` is `t ↦ exp (a t)`: `u t * exp (-(a t))` has
-- derivative zero, so it keeps its value `1` at `t = 0`.
private theorem eq_cexp_of_hasDerivAt {a : ℂ} {u : ℝ → ℂ} (hu : ∀ s : ℝ, HasDerivAt u (a * u s) s)
    (hu0 : u 0 = 1) (t : ℝ) : u t = cexp (a * t) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u s * cexp (-(a * s))) 0 s := by
    intro s
    have h₁ : HasDerivAt (fun s : ℝ => -(a * (s : ℂ))) (-a) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).const_mul a).neg.comp_ofReal
    convert (hu s).mul h₁.cexp using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [hu0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
  calc u t = u t * cexp (-(a * t)) * cexp (a * t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = cexp (a * t) := by rw [hconst, one_mul]

/-- **Amplitudes in a symmetric two-state linear system.** Let $\kappa, M, \Delta \in \mathbb{C}$,
and let $H$ be the $2 \times 2$ complex matrix with both diagonal entries $M$ and both
off-diagonal entries $\Delta$. Let $c : \mathbb{R} \to \mathbb{C}^2$ be differentiable with
$c'(t) = \kappa H c(t)$ for every real $t$ and $c(0) = (1, 0)$. Then for every real $t$, its
components are
$c_1(t) = \tfrac12 \big(e^{\kappa (M + \Delta) t} + e^{\kappa (M - \Delta) t}\big)$ and
$c_2(t) = \tfrac12 \big(e^{\kappa (M + \Delta) t} - e^{\kappa (M - \Delta) t}\big)$.

In particular there is only one such $c$. With $\kappa = -i/\hbar$ for a nonzero real $\hbar$,
the equation is $i \hbar c' = H c$.

Source: derived here, as the expansion of the ATLAS roadmap page *Oscillation probability in a
symmetric two-state decay model* computes it for $\kappa = -i/\hbar$. -/
theorem symmetricTwoState_amplitudes {κ M Δ : ℂ} (c : ℝ → Fin 2 → ℂ)
    (hc : ∀ t : ℝ, HasDerivAt c (κ • (!![M, Δ; Δ, M] *ᵥ c t)) t) (h0 : c 0 = ![1, 0]) (t : ℝ) :
    c t 0 = (cexp (κ * (M + Δ) * t) + cexp (κ * (M - Δ) * t)) / 2 ∧
      c t 1 = (cexp (κ * (M + Δ) * t) - cexp (κ * (M - Δ) * t)) / 2 := by
  have hc₀ : ∀ s : ℝ, HasDerivAt (fun s => c s 0) (κ * (M * c s 0 + Δ * c s 1)) s := fun s => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hc s) 0
  have hc₁ : ∀ s : ℝ, HasDerivAt (fun s => c s 1) (κ * (Δ * c s 0 + M * c s 1)) s := fun s => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.1 (hc s) 1
  have hu := eq_cexp_of_hasDerivAt (a := κ * (M + Δ)) (u := fun s => c s 0 + c s 1)
    (fun s => by convert (hc₀ s).add (hc₁ s) using 1; ring) (by simp [h0]) t
  have hw := eq_cexp_of_hasDerivAt (a := κ * (M - Δ)) (u := fun s => c s 0 - c s 1)
    (fun s => by convert (hc₀ s).sub (hc₁ s) using 1; ring) (by simp [h0]) t
  exact ⟨by linear_combination (hu + hw) / 2, by linear_combination (hu - hw) / 2⟩

-- The exponent `-(i / ħ) λ t` for an eigenvalue `λ = E - (i / 2) ħ Γ`.
private theorem exponent_eq {hbar : ℝ} (hh : hbar ≠ 0) {lam : ℂ} {E G : ℝ}
    (hlam : lam = ↑E - I / 2 * ↑hbar * ↑G) (t : ℝ) :
    -(I / ↑hbar) * lam * t = ((-G * t / 2 : ℝ) : ℂ) + ((-E * t / hbar : ℝ) : ℂ) * I := by
  have hne : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  subst hlam
  push_cast
  field_simp
  linear_combination ((hbar : ℂ) * G * t) * I_sq

-- The squared norm of `(exp (x₁ + y₁ i) ± exp (x₂ + y₂ i)) / 2`.
private theorem norm_sq_half_exp {x₁ y₁ x₂ y₂ : ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(cexp (x₁ + y₁ * I) + s * cexp (x₂ + y₂ * I)) / 2‖ ^ 2 =
      1 / 4 * (Real.exp x₁ * Real.exp x₁ + Real.exp x₂ * Real.exp x₂ +
        2 * s * (Real.exp x₁ * Real.exp x₂) * (Real.cos y₂ * Real.cos y₁ +
          Real.sin y₂ * Real.sin y₁)) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
    Complex.exp_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul,
    add_zero, zero_add]
  linear_combination (1 / 4 * Real.exp x₁ ^ 2) * Real.sin_sq_add_cos_sq y₁ +
    (1 / 4 * Real.exp x₂ ^ 2) * (s * s * Real.sin_sq_add_cos_sq y₂) +
    (1 / 4 * Real.exp x₂ ^ 2) * hs2

/-- Let `hbar > 0` (Planck's constant over `2 * π`) and `M, Δ : ℂ`, and let
`H = !![M, Δ; Δ, M]` be the non-Hermitian effective Hamiltonian with equal diagonal entries and
equal off-diagonal entries. Its eigenvalues `M + Δ` and `M - Δ` are written
`Ep - (i / 2) * hbar * Gp` and `Em - (i / 2) * hbar * Gm`, with `Ep, Em, Gp, Gm` real (the
page's `E₊, E₋, Γ₊, Γ₋`). Let `c : ℝ → Fin 2 → ℂ` be the solution of
`i * hbar * c' t = H *ᵥ c t` with `c 0 = e₁`, that is `![1, 0]`. Then for every `t : ℝ`,
the squared amplitudes `‖c t 0‖ ^ 2 = (1 / 4) * (exp (-Gp * t) + exp (-Gm * t) +
2 * exp (-(Gp + Gm) * t / 2) * cos ((Ep - Em) * t / hbar))`, and `‖c t 1‖ ^ 2` is the same
expression with the sign of the interference term reversed.

The statement is an identity between squared amplitudes, for all real `t` and all real
`Gp, Gm`; it needs no sign condition. Reading these as probabilities needs `Gp, Gm ≥ 0` and
`t ≥ 0`, and even then the two weights sum to the survival weight, not necessarily to one.
In the neutral-kaon reading the base states
carry opposite strangeness and `Gp, Gm ≥ 0` are the decay rates of the eigenstates
`(e₁ ± e₂) / √2`; the equal diagonal and symmetric off-diagonal entries are assumptions of this
model, which ignores the small violation of the combined charge-conjugation and parity symmetry.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 11-5. -/
public theorem symmetricTwoState_decay_amplitudes {hbar : ℝ} (hh : 0 < hbar) {M Δ : ℂ}
    {Ep Em Gp Gm : ℝ} (hPlus : M + Δ = ↑Ep - I / 2 * ↑hbar * ↑Gp)
    (hMinus : M - Δ = ↑Em - I / 2 * ↑hbar * ↑Gm) (c : ℝ → Fin 2 → ℂ)
    (hc : ∀ t : ℝ, HasDerivAt c (-(I / ↑hbar) • (!![M, Δ; Δ, M] *ᵥ c t)) t) (h0 : c 0 = ![1, 0]) :
    ∀ t : ℝ,
      ‖c t 0‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) +
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar)) ∧
      ‖c t 1‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) -
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar)) := by
  intro t
  obtain ⟨h₁, h₂⟩ := symmetricTwoState_amplitudes c hc h0 t
  rw [exponent_eq hh.ne' hPlus, exponent_eq hh.ne' hMinus] at h₁ h₂
  have hA : Real.exp (-Gp * t) = Real.exp (-Gp * t / 2) * Real.exp (-Gp * t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hB : Real.exp (-Gm * t) = Real.exp (-Gm * t / 2) * Real.exp (-Gm * t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hC : Real.exp (-(Gp + Gm) * t / 2) = Real.exp (-Gp * t / 2) * Real.exp (-Gm * t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hD : Real.cos ((Ep - Em) * t / hbar) =
      Real.cos (-Em * t / hbar) * Real.cos (-Ep * t / hbar) +
        Real.sin (-Em * t / hbar) * Real.sin (-Ep * t / hbar) := by
    rw [← Real.cos_sub]; ring_nf
  have e₁ := norm_sq_half_exp (x₁ := -Gp * t / 2) (y₁ := -Ep * t / hbar) (x₂ := -Gm * t / 2)
    (y₂ := -Em * t / hbar) 1 (Or.inl rfl)
  have e₂ := norm_sq_half_exp (x₁ := -Gp * t / 2) (y₁ := -Ep * t / hbar) (x₂ := -Gm * t / 2)
    (y₂ := -Em * t / hbar) (-1) (Or.inr rfl)
  simp only [Complex.ofReal_one, one_mul] at e₁
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at e₂
  rw [h₁, h₂, hA, hB, hC, hD, e₁, e₂]
  constructor <;> ring

end WantedExt.Physics
