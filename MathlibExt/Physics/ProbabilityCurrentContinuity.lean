/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Probability current and continuity in an electromagnetic field

`WantedExt.Physics.ProbabilityCurrentContinuity.timePartial` and
`WantedExt.Physics.ProbabilityCurrentContinuity.spatialPartial` define coordinate derivatives.
`WantedExt.Physics.ProbabilityCurrentContinuity.kineticOperator` expands minimally coupled
momentum, and `WantedExt.Physics.ProbabilityCurrentContinuity.density` and
`WantedExt.Physics.ProbabilityCurrentContinuity.current` define probability density and current.

## Main results

`WantedExt.Physics.probability_current_continuity` proves local probability conservation by
differentiating the density and the current with the product rule and taking the imaginary part
of the Schrödinger equation multiplied by the conjugate of ψ.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-1–21-3, equations (21.3), (21.7), (21.11)–(21.12);
§21-1, Eq. (21.3); §21-2, Eqs. (21.7), (21.11), (21.12): from the Schrödinger equation the
source derives the continuity equation for the probability density and current, and reads it
as local conservation of probability.
-/

public section

open scoped BigOperators

namespace WantedExt.Physics

namespace ProbabilityCurrentContinuity

/-- **Time derivative at fixed position.**
At $(t,x)$ this is the derivative of $s\mapsto f(s,x)$ at $s=t$, or zero if that derivative
does not exist. -/
public noncomputable def timePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (p : ℝ × (Fin d → ℝ)) : E :=
  deriv (fun t => f (t, p.2)) p.1

/-- **Spatial derivative along a coordinate axis at fixed time.**
For the $j$th unit vector $e_j$, this is the derivative of $s\mapsto f(t,x+s e_j)$ at
$s=0$, or zero if that derivative does not exist. -/
public noncomputable def spatialPartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (j : Fin d)
    (p : ℝ × (Fin d → ℝ)) : E :=
  lineDeriv ℝ (fun x => f (p.1, x)) p.2 (Pi.single j 1)

/-- **Expanded square of the minimally coupled momentum.**
For a real vector potential $A$ and complex field $\psi$, its value is

$$
-\hbar^2\sum_j\partial_j^2\psi+i\hbar q\sum_j\partial_j(A_j\psi)
+i\hbar q\sum_j A_j\partial_j\psi+q^2(\sum_j A_j^2)\psi.
$$

All terms are evaluated at the same point; a coordinate derivative is zero when undefined. -/
public noncomputable def kineticOperator {d : ℕ} (ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℂ :=
  -((ℏ : ℂ) ^ 2) * (∑ j, spatialPartial (spatialPartial ψ j) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) *
      (∑ j, spatialPartial (fun r => (A r j : ℂ) * ψ r) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) * (∑ j, (A p j : ℂ) * spatialPartial ψ j p) +
    ((q ^ 2 * (∑ j, A p j ^ 2) : ℝ) : ℂ) * ψ p

/-- **Probability density of a wavefunction.**
At $(t,x)$ the density is $\rho(t,x)=|\psi(t,x)|^2$. -/
public noncomputable def density {d : ℕ} (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℝ :=
  Complex.normSq (ψ p)

/-- **Probability current in kinetic-momentum form.**
The $j$th component at $(t,x)$ is
$J_j=m^{-1}\operatorname{Re}(\overline\psi\,[-i\hbar\partial_j\psi-qA_j\psi])$,
with all fields evaluated at $(t,x)$. The value at $m=0$ is zero. -/
public noncomputable def current {d : ℕ} (m ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) (j : Fin d) : ℝ :=
  (starRingEnd ℂ (ψ p) *
    (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p - ((q * A p j : ℝ) : ℂ) * ψ p)).re / m

end ProbabilityCurrentContinuity

open ProbabilityCurrentContinuity

/-- **Local conservation of probability for a charged Schrödinger field.**
Let $I$ be an open time interval and $U\subseteq\mathbb R^3$ open, and let
$m,\hbar>0$ and $q\in\mathbb R$. On $I\times U$ the real scalar potential $\varphi$ and
real vector potential $A$ are continuous, and all first spatial partials of $A$ are continuous.
The complex field $\psi$ has continuous first time, first spatial and second spatial partials.
Suppose $i\hbar\partial_t\psi=(2m)^{-1}D\cdot D\psi+q\varphi\psi$, where
$D=-i\hbar\nabla-qA$. With $\rho=|\psi|^2$ and the current
$J=m^{-1}\operatorname{Re}(\overline\psi D\psi)$, $\partial_t\rho+\nabla\cdot J=0$ on $I\times U$.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-1–21-3, equations (21.3), (21.7), (21.11)–(21.12);
§21-1, Eq. (21.3); §21-2, Eqs. (21.7), (21.11), (21.12): from the Schrödinger equation the
source derives the continuity equation for the probability density and current, and reads it
as local conservation of probability. This statement
assumes in addition the continuity and differentiability hypotheses on $\varphi$, $A$ and
$\psi$ stated above, which the source leaves implicit. -/
public theorem probability_current_continuity
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin 3 → ℝ) → ℝ) (A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ψ : ℝ × (Fin 3 → ℝ) → ℂ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hψTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : ContinuousOn (timePartial ψ) (I ×ˢ U))
    (hψSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, ContinuousOn (spatialPartial ψ j) (I ×ˢ U))
    (hψSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial ψ k) j) (I ×ˢ U))
    (hSchrodinger : ∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) :
    let ρ := density ψ
    let J := current m ℏ q A ψ
    let divJ := fun p => ∑ j, spatialPartial (fun r => J r j) j p
    ∀ p ∈ I ×ˢ U, timePartial ρ p + divJ p = 0 := by
  have _ := hI.prod hU
  have _ := hInterval
  have _ := hφ
  have _ := hA
  have _ := hASpaceCont
  have _ := hψTimeCont
  have _ := hψSpaceCont
  have _ := hψSpaceSpaceCont
  dsimp only
  intro p hp
  have htime := hψTime p hp
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 htime
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 htime
  have hρ : timePartial (density ψ) p =
      2 * ((ψ p).re * (timePartial ψ p).re + (ψ p).im * (timePartial ψ p).im) := by
    have hd := (hre.mul hre).add (him.mul him)
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Prod.mk.eta] at hd
    have he := hd.deriv
    change timePartial (density ψ) p = _ at he
    rw [he]
    ring
  have hprod : ∀ j, spatialPartial (fun r => (A r j : ℂ) * ψ r) j p =
      (((spatialPartial A j p) j : ℝ) : ℂ) * ψ p +
        (A p j : ℂ) * spatialPartial ψ j p := by
    intro j
    have ha := (hasDerivAt_pi.mp (hASpace j p hp)) j
    have hd := ha.ofReal_comp.mul (hψSpace j p hp)
    simpa only [spatialPartial, HasLineDerivAt, lineDeriv, Pi.mul_def, zero_smul, add_zero,
      Prod.mk.eta] using hd.deriv
  have hJ : ∀ j, spatialPartial (fun r => current m ℏ q A ψ r j) j p =
      (ℏ * ((ψ p).re * (spatialPartial (spatialPartial ψ j) j p).im -
        (ψ p).im * (spatialPartial (spatialPartial ψ j) j p).re) -
        q * ((spatialPartial A j p) j * ((ψ p).re ^ 2 + (ψ p).im ^ 2) +
          2 * A p j * ((ψ p).re * (spatialPartial ψ j p).re +
            (ψ p).im * (spatialPartial ψ j p).im))) / m := by
    intro j
    have ha := (hasDerivAt_pi.mp (hASpace j p hp)) j
    have hs := hψSpace j p hp
    have hss := hψSpaceSpace j j p hp
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hs
    change HasDerivAt (fun t => starRingEnd ℂ (ψ (p.1, p.2 + t • Pi.single j 1)))
      (starRingEnd ℂ (spatialPartial ψ j p)) 0 at hc
    have hd := hc.mul ((hss.const_mul (-Complex.I * (ℏ : ℂ))).sub
      ((ha.const_mul q).ofReal_comp.mul hs))
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).div_const m
    have he := hr.deriv
    simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Complex.reCLM_apply,
      zero_smul, add_zero, Prod.mk.eta] at he
    change spatialPartial (fun r => current m ℏ q A ψ r j) j p = _ at he
    rw [he]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hρ]
  simp only [hJ, Fin.sum_univ_three]
  have hden : ((2 * m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hm.ne'
  have hS := hSchrodinger p hp
  field_simp [hden] at hS
  have hSi := congrArg (fun z : ℂ => (starRingEnd ℂ (ψ p) * z).im) hS
  simp only [kineticOperator, hprod, Fin.sum_univ_three, pow_two, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] at hSi
  field_simp [hm.ne']
  apply mul_left_cancel₀ hℏ.ne'
  ring_nf at hSi ⊢
  linarith only [hSi]

end WantedExt.Physics
