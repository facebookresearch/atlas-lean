/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TuringPatterns
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

@[expose] public section

/-!
# Turing instability in a bacteria–phagocyte model of patchy intestinal inflammation

Nadin, Ogier-Denis, Toledo and Zaag model the bacteria `β` that have crossed the epithelial
barrier and the phagocytes `γ` on an interval with Neumann boundary conditions by

  `∂ₜβ - d_b ∂ₓₓβ = r_b (1 - β / b_i) β - a β γ / (s_b + β) + f_e (1 - β / b_i) γ`,
  `∂ₜγ - d_c ∂ₓₓγ = f_b β - r_c γ`

(arXiv:2007.13587, Section 2, Eq. (1)). The wanted theorems state the invariant region
(Propositions 41 and 42), the homogeneous steady states, the kinetic stability of the positive
one (Proposition 43) and its Turing instability for a small diffusion ratio `d_b / d_c`
(Proposition 44), and that the parameter set of Proposition 44 is non-empty (Section 5).
-/

namespace WantedExt.Biology.BacteriaPhagocyteTuringWanted

open Set MathlibExt.Biology.Dynamics.TuringPatterns

/-- **Kinetic parameters of the bacteria–phagocyte model**, all positive: the bacterial growth
rate `r_b`, the luminal bacterial density `b_i` (a carrying capacity), the maximal phagocytosis
rate `a` and half-saturation `s_b` of the Holling type II term, the epithelial damage `f_e` caused
by phagocytes, the recruitment rate `f_b` and the death rate `r_c` of phagocytes.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Section 2. -/
structure Params where
  /-- The bacterial growth rate `r_b`. -/
  rb : ℝ
  /-- The luminal bacterial density `b_i`. -/
  bi : ℝ
  /-- The maximal phagocytosis rate `a`. -/
  a : ℝ
  /-- The half-saturation density `s_b`. -/
  sb : ℝ
  /-- The epithelial damage rate `f_e`. -/
  fe : ℝ
  /-- The phagocyte recruitment rate `f_b`. -/
  fb : ℝ
  /-- The phagocyte death rate `r_c`. -/
  rc : ℝ
  rb_pos : 0 < rb
  bi_pos : 0 < bi
  a_pos : 0 < a
  sb_pos : 0 < sb
  fe_pos : 0 < fe
  fb_pos : 0 < fb
  rc_pos : 0 < rc

/-- **Bacterial reaction term** `r_b (1 - β / b_i) β - a β γ / (s_b + β) + f_e (1 - β / b_i) γ`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Eq. (1). -/
noncomputable def bacteriaRate (p : Params) (β γ : ℝ) : ℝ :=
  p.rb * (1 - β / p.bi) * β - p.a * β * γ / (p.sb + β) + p.fe * (1 - β / p.bi) * γ

/-- **Phagocyte reaction term** `f_b β - r_c γ`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Eq. (1). -/
def phagocyteRate (p : Params) (β γ : ℝ) : ℝ :=
  p.fb * β - p.rc * γ

/-- **Kinetics** `(β, γ) ↦ (bacteriaRate, phagocyteRate)` of the model without diffusion.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Eq. (3). -/
noncomputable def kinetics (p : Params) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![bacteriaRate p (x 0) (x 1), phagocyteRate p (x 0) (x 1)]

/-- **Positive homogeneous steady state**: `β > 0`, `γ > 0` and both reaction terms vanish at
`(β, γ)`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Section 4.2, Eq. (2). -/
def IsPositiveSteadyState (p : Params) (β γ : ℝ) : Prop :=
  0 < β ∧ 0 < γ ∧ bacteriaRate p β γ = 0 ∧ phagocyteRate p β γ = 0

/-- **Jacobian of the kinetics at `(β, γ)`**, rows `(bacteria, phagocytes)`, columns `(β, γ)`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Section 4.2. -/
noncomputable def steadyJacobian (p : Params) (β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  MetaMathlibExt.jacobianMatrix (kinetics p) ![β, γ]

/-- **The quantity `J₁₁`** `a κ β² / (s_b + β)² - r_b β / b_i - f_e κ` with `κ = f_b / r_c`, which
is the derivative of the bacterial reaction term in `β` at the positive steady state.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Eqs. (4) and (5). -/
noncomputable def turingIndex (p : Params) (β : ℝ) : ℝ :=
  p.a * (p.fb / p.rc) * β ^ 2 / (p.sb + β) ^ 2 - p.rb * (β / p.bi) - p.fe * (p.fb / p.rc)

/-- **Classical solution with Neumann boundary conditions on `[0, ℓ]`.** `(β, γ)` is continuous on
`[0, ∞) × [0, ℓ]`; for every `t > 0`, `x ↦ β t x` and `x ↦ γ t x` are `C²` with zero derivative at
`0` and `ℓ`, and for `x ∈ (0, ℓ)`, `∂ₜβ = d_b ∂ₓₓβ + bacteriaRate(β, γ)` and
`∂ₜγ = d_c ∂ₓₓγ + phagocyteRate(β, γ)`. The initial data are `β 0` and `γ 0`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Eq. (1). -/
def IsSolution (p : Params) (db dc ℓ : ℝ) (β γ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry β) (Ici 0 ×ˢ Icc 0 ℓ) ∧
    ContinuousOn (Function.uncurry γ) (Ici 0 ×ˢ Icc 0 ℓ) ∧
    (∀ t > 0, ContDiff ℝ 2 (β t) ∧ ContDiff ℝ 2 (γ t)) ∧
    (∀ t > 0, deriv (β t) 0 = 0 ∧ deriv (β t) ℓ = 0 ∧ deriv (γ t) 0 = 0 ∧ deriv (γ t) ℓ = 0) ∧
    ∀ t > 0, ∀ x ∈ Ioo 0 ℓ,
      HasDerivAt (fun s => β s x)
        (db * deriv (deriv (β t)) x + bacteriaRate p (β t x) (γ t x)) t ∧
      HasDerivAt (fun s => γ s x)
        (dc * deriv (deriv (γ t)) x + phagocyteRate p (β t x) (γ t x)) t

/-- **Invariant region** (Propositions 41 and 42). For `d_b, d_c, ℓ > 0` and a classical
solution on `[0, ℓ]` with non-negative initial data: `β` and `γ` stay non-negative; and if
moreover `β(0, x) < b_i` on `[0, ℓ]`, then `β(t, x) < b_i` for all `t > 0` and `x ∈ [0, ℓ]`, and
`∫₀^ℓ γ(t, x)² dx` is bounded uniformly in `t > 0`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Propositions 41 and 42.
-/
theorem_wanted invariantRegion (p : Params) {db dc ℓ : ℝ} (hdb : 0 < db) (hdc : 0 < dc)
    (hℓ : 0 < ℓ) {β γ : ℝ → ℝ → ℝ} (hs : IsSolution p db dc ℓ β γ)
    (h0 : ∀ x ∈ Icc 0 ℓ, 0 ≤ β 0 x ∧ 0 ≤ γ 0 x) :
    (∀ t ≥ 0, ∀ x ∈ Icc 0 ℓ, 0 ≤ β t x ∧ 0 ≤ γ t x) ∧
    ((∀ x ∈ Icc 0 ℓ, β 0 x < p.bi) →
      (∀ t > 0, ∀ x ∈ Icc 0 ℓ, β t x < p.bi) ∧
      ∃ C, ∀ t > 0, ∫ x in (0 : ℝ)..ℓ, γ t x ^ 2 ≤ C)

/-- **Homogeneous steady states** (Section 4.2). The trivial state `(0, 0)` is a steady state of
the kinetics, and the Jacobian there has an eigenvalue with positive real part; there is exactly
one positive steady state `(β̄, γ̄)`, and it satisfies `β̄ < b_i`, `γ̄ = κ β̄` with `κ = f_b / r_c`,
and `(r_b + f_e κ)(1 - β̄ / b_i) = a κ β̄ / (s_b + β̄)`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Section 4.2, Eq. (2), and
Proposition 43. -/
theorem_wanted steadyStates (p : Params) :
    kinetics p 0 = 0 ∧
    (∃ μ ∈ spectrum ℂ ((MetaMathlibExt.jacobianMatrix (kinetics p) 0).map (algebraMap ℝ ℂ)),
      0 < μ.re) ∧
    (∃! x : ℝ × ℝ, IsPositiveSteadyState p x.1 x.2) ∧
    ∀ β γ, IsPositiveSteadyState p β γ →
      β < p.bi ∧ γ = p.fb / p.rc * β ∧
      (p.rb + p.fe * (p.fb / p.rc)) * (1 - β / p.bi) = p.a * (p.fb / p.rc) * β / (p.sb + β)

/-- **Kinetic stability** (Proposition 43). At the positive steady state `(β̄, γ̄)`, the entry
`J₁₁` of the Jacobian of the kinetics is `a κ β̄² / (s_b + β̄)² - r_b θ - f_e κ` with
`θ = β̄ / b_i`, and the steady state is linearly stable for the kinetics (every eigenvalue of the
Jacobian has negative real part) iff `J₁₁ < r_c`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Proposition 43, Eq. (4).
-/
theorem_wanted kinetic_stability (p : Params) {β γ : ℝ} (hs : IsPositiveSteadyState p β γ) :
    steadyJacobian p β γ 0 0 = turingIndex p β ∧
    ((steadyJacobian p β γ).IsHurwitz ↔ turingIndex p β < p.rc)

/-- **Turing instability for a small diffusion ratio** (Proposition 44). If
`0 < J₁₁ < r_c` at the positive steady state, there is `δ₀ > 0` such that for all `d_b, d_c > 0`
with `d_b / d_c < δ₀` the steady state is linearly stable for the kinetics while some Fourier mode
of the linearized reaction–diffusion system is unstable (`IsUnstableMode`), and the set of
unstable wavenumbers is bounded.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Proposition 44, Eq. (5).
-/
theorem_wanted turing_instability_of_lt (p : Params) {β γ : ℝ}
    (hs : IsPositiveSteadyState p β γ) (h0 : 0 < turingIndex p β) (h1 : turingIndex p β < p.rc) :
    ∃ δ₀ > 0, ∀ db dc : ℝ, 0 < db → 0 < dc → db / dc < δ₀ →
      (steadyJacobian p β γ).IsHurwitz ∧
      (∃ k, IsUnstableMode (steadyJacobian p β γ) db dc k) ∧
      Bornology.IsBounded {k | IsUnstableMode (steadyJacobian p β γ) db dc k}

/-- **The Turing parameter set is non-empty** (Section 5). Some parameters have a positive
steady state with `0 < J₁₁ < r_c`.

Source: G. Nadin, E. Ogier-Denis, A. I. Toledo and H. Zaag, *A Turing mechanism in order to
explain the patchy nature of Crohn's disease*, arXiv:2007.13587 (2020), Section 5. -/
theorem_wanted exists_turingIndex_mem :
    ∃ (p : Params) (β γ : ℝ), IsPositiveSteadyState p β γ ∧
      0 < turingIndex p β ∧ turingIndex p β < p.rc

end WantedExt.Biology.BacteriaPhagocyteTuringWanted
