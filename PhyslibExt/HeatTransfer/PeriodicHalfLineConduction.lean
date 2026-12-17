/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials
public import PhyslibExt.Circuits.RMSAveragePower
public import PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions

/-!
# Periodic heat conduction on a half-line

## i. Overview

The ground below a flat surface is the half-line of depths $x \ge 0$, and its temperature
$u(x, t)$ obeys the heat equation $u_t = k\,u_{xx}$ with thermal diffusivity $k$, positive in the
physical setting. The surface temperature swings about a zero mean as $A_0 \cos(\omega t)$, with
amplitude $A_0$ and angular frequency $\omega = 2\pi\nu$ of a frequency $\nu$. The definition
needs no sign conditions on $k$, $\nu$ and $A_0$ and states none. The steady periodic response is
the temperature field that oscillates at the same frequency at every depth, stays bounded at depth
and needs no initial temperature. In complex notation it is the real part of
$X(x)\,e^{i\omega t}$ for a complex depth amplitude $X$ with $X(0) = A_0$.

Fields are real functions on $\mathbb{R}^2$ whose coordinate $0$ is the depth and whose
coordinate $1$ is the time, so that the partial derivatives along the coordinate axes give $u_t$
and $u_{xx}$.

## ii. Key results

- `IsBoundedSteadyPeriodicResponse`: the bounded steady periodic response of the half-line heat
  problem with a sinusoidal surface temperature.

## iii. Table of contents

- A. The half-line problem with a sinusoidal surface temperature

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2)][lebl2026diffyqs]
-/

@[expose] public section

namespace PhyslibExt.HeatTransfer.PeriodicHalfLineConduction

open MetaMathlibExt (partialDeriv)
open PhyslibExt.Circuits.RMSAveragePower (peakWaveform)
open PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions (angularFrequency)

/-! ## A. The half-line problem with a sinusoidal surface temperature -/

/-- **Half-line heat problem with sinusoidal surface temperature.** Let $k$, $\nu$ and $A_0$ be
real numbers, let $\omega = 2\pi\nu$, and let $u$ be a real function of the points $(x, t)$ of
$\mathbb{R}^2$, where $x$ is the depth below the surface and $t$ the time. Then $u$ is a bounded
steady periodic response of the half-line heat problem with thermal diffusivity $k$, frequency
$\nu$ and surface amplitude $A_0$ when all of the following hold.

* $u$ is twice continuously differentiable on the half-plane $x > 0$ and continuous on the closed
  half-plane $x \ge 0$.
* $u$ solves the problem with the zero-mean surface temperature $A_0 \cos(\omega t)$:
  $$u_t = k\,u_{xx} \quad (x > 0), \qquad u(0, t) = A_0 \cos(\omega t) \quad (t \in \mathbb{R}),$$
  with $u_t$ the partial derivative of $u$ in $t$ and $u_{xx}$ its second partial derivative
  in $x$.
* There is a function $X : \mathbb{R} \to \mathbb{C}$ with $X(0) = A_0$, bounded as
  $x \to \infty$, such that for all $x \ge 0$ and all $t$
  $$u(x, t) = \operatorname{Re}\bigl(X(x)\,e^{i\omega t}\bigr)
    = V(x) \cos(\omega t) + W(x) \sin(\omega t),$$
  where $V(x) = \operatorname{Re} X(x)$ and $W(x) = -\operatorname{Im} X(x)$. In complex notation,
  $u = \operatorname{Re} h$ for $h(x, t) = X(x)\,e^{i\omega t}$.

No initial temperature is prescribed.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2, Figure 5.5
and equation (5.11), p. 289; equation (5.12), p. 290; boundedness of the depth amplitude,
p. 291)][lebl2026diffyqs]. There the soil has a positive diffusivity $k$, the surface temperature
swings by an amplitude $A_0 > 0$ about its yearly mean, taken to be zero, and the angular frequency
$\omega > 0$ makes one cycle per year; the regularity of the solution is left implicit. -/
def IsBoundedSteadyPeriodicResponse (k ν A₀ : ℝ) (u : (Fin 2 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u {p | 0 < p 0} ∧ ContinuousOn u {p | 0 ≤ p 0} ∧
  (∀ p : Fin 2 → ℝ, 0 < p 0 → partialDeriv u 1 p = k * partialDeriv (partialDeriv u 0) 0 p) ∧
  (∀ t : ℝ, u ![0, t] = A₀ * Real.cos (angularFrequency ν * t)) ∧
  ∃ X : ℝ → ℂ, X 0 = A₀ ∧ (∃ C : ℝ, ∀ᶠ x in Filter.atTop, ‖X x‖ ≤ C) ∧
    ∀ x : ℝ, 0 ≤ x → ∀ t : ℝ, u ![x, t] = peakWaveform (X x) (angularFrequency ν) t

end PhyslibExt.HeatTransfer.PeriodicHalfLineConduction
