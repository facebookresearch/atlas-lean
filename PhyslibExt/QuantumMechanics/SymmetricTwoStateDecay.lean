/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Squared amplitudes in a symmetric two-state decay model

## i. Overview

Adding and subtracting the two coordinate equations gives independent scalar equations.
An integrating factor determines each mode, including when their eigenvalues coincide.
Recombining the modes gives opposite signs for the interference term in the two coordinates.

## ii. Key result

`WantedExt.Physics.symmetricTwoState_decay_amplitudes` gives both squared amplitudes for
arbitrary real rates and times. It does not assert a normalized probability distribution.

## iii. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III,
  [§11-5](https://www.feynmanlectures.caltech.edu/III_11.html#Ch11-S5), for the neutral-kaon model.
-/

open Matrix Complex
open scoped ComplexConjugate

namespace WantedExt.Physics

private lemma eq_exp_of_hasDerivAt_mul {u : ℝ → ℂ} {a : ℂ}
    (hu : ∀ t, HasDerivAt u (a * u t) t) (h0 : u 0 = 1) (t : ℝ) :
    u t = Complex.exp (a * (t : ℂ)) := by
  have hprod (s : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (-a * (x : ℂ)) * u x) 0 s := by
    have he : HasDerivAt (fun x : ℝ => Complex.exp (-a * (x : ℂ)))
        (Complex.exp (-a * (s : ℂ)) * -a) s := by
      simpa only [id_eq, ofReal_one, mul_one] using
        (((hasDerivAt_id s).ofReal_comp).const_mul (-a)).cexp
    have h := he.mul (hu s)
    change HasDerivAt (fun x : ℝ => Complex.exp (-a * (x : ℂ)) * u x) _ s at h
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hprod s).differentiableAt)
    (fun s => (hprod s).deriv) t 0
  have hone : Complex.exp (-a * (t : ℂ)) * u t = 1 := by
    simpa [h0] using hc
  calc
    u t = Complex.exp (a * (t : ℂ)) * (Complex.exp (-a * (t : ℂ)) * u t) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (a * (t : ℂ)) := by rw [hone, mul_one]

private lemma modeExponent_parts {hbar : ℝ} (hh : hbar ≠ 0) (E G t : ℝ) :
    let w := -(I / (hbar : ℂ)) * ((E : ℂ) - I / 2 * (hbar : ℂ) * (G : ℂ)) * (t : ℂ)
    w.re = -G * t / 2 ∧ w.im = -(E * t / hbar) := by
  have hrate : I / 2 * (hbar : ℂ) * (G : ℂ) = I * (↑(hbar * G / 2) : ℂ) := by
    push_cast
    ring
  dsimp only
  rw [hrate, div_eq_mul_inv I, ← ofReal_inv]
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;>
    field_simp

private lemma norm_div_two_sq (z : ℂ) : ‖z / 2‖ ^ 2 = 1 / 4 * normSq z := by
  rw [norm_div, normSq_eq_norm_sq, div_pow]
  norm_num
  ring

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
  let a : ℂ := -(I / ↑hbar)
  have d₀ (s : ℝ) : HasDerivAt (fun x => c x 0) (a * (M * c s 0 + Δ * c s 1)) s := by
    simpa [a, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using (hasDerivAt_pi.mp (hc s)) (0 : Fin 2)
  have d₁ (s : ℝ) : HasDerivAt (fun x => c x 1) (a * (Δ * c s 0 + M * c s 1)) s := by
    simpa [a, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using (hasDerivAt_pi.mp (hc s)) (1 : Fin 2)
  have dPlus (s : ℝ) : HasDerivAt (fun x => c x 0 + c x 1)
      ((a * (M + Δ)) * (c s 0 + c s 1)) s := by
    convert (d₀ s).add (d₁ s) using 1
    ring
  have dMinus (s : ℝ) : HasDerivAt (fun x => c x 0 - c x 1)
      ((a * (M - Δ)) * (c s 0 - c s 1)) s := by
    convert (d₀ s).sub (d₁ s) using 1
    ring
  intro t
  let wp := a * (M + Δ) * (t : ℂ)
  let wm := a * (M - Δ) * (t : ℂ)
  have hsum : c t 0 + c t 1 = Complex.exp wp :=
    eq_exp_of_hasDerivAt_mul dPlus (by simp [h0]) t
  have hsub : c t 0 - c t 1 = Complex.exp wm :=
    eq_exp_of_hasDerivAt_mul dMinus (by simp [h0]) t
  have coord₀ : c t 0 = (Complex.exp wp + Complex.exp wm) / 2 := by
    rw [← hsum, ← hsub]
    ring
  have coord₁ : c t 1 = (Complex.exp wp - Complex.exp wm) / 2 := by
    rw [← hsum, ← hsub]
    ring
  have hp : wp.re = -Gp * t / 2 ∧ wp.im = -(Ep * t / hbar) := by
    simpa only [wp, a, hPlus] using modeExponent_parts hh.ne' Ep Gp t
  have hm : wm.re = -Gm * t / 2 ∧ wm.im = -(Em * t / hbar) := by
    simpa only [wm, a, hMinus] using modeExponent_parts hh.ne' Em Gm t
  have hnorm (w : ℂ) (G : ℝ) (hw : w.re = -G * t / 2) :
      normSq (Complex.exp w) = Real.exp (-G * t) := by
    rw [normSq_eq_norm_sq, Complex.norm_exp, pow_two, ← Real.exp_add, hw]
    congr 1
    ring
  have hinter : (Complex.exp wp * conj (Complex.exp wm)).re =
      Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_re, add_re, add_im, conj_re, conj_im,
      hp.1, hp.2, hm.1, hm.2]
    rw [show -Gp * t / 2 + -Gm * t / 2 = -(Gp + Gm) * t / 2 by ring,
      show -(Ep * t / hbar) + -(-(Em * t / hbar)) = -((Ep - Em) * t / hbar) by ring,
      Real.cos_neg]
  constructor
  · rw [coord₀, norm_div_two_sq, normSq_add, hnorm wp Gp hp.1, hnorm wm Gm hm.1, hinter]
    ring
  · rw [coord₁, norm_div_two_sq, normSq_sub, hnorm wp Gp hp.1, hnorm wm Gm hm.1, hinter]
    ring

end WantedExt.Physics
