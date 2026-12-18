/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# A root field on the state disc

For real numbers `M`, `δ` and `m`, this file defines

* `rootPowerField M δ m`: the map `w ↦ M ((1 + w/δ)/2)^{1/m}` on `ℂ`, with Mathlib's principal
  complex power;
* `IsRootPowerSolution M δ m U w`: the map `w` solves the initial value problem
  `w'(z) = F(w(z))`, `w(0) = 0`, for this field `F` on the set `U`, with values in the disc
  `|w| < δ`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Metric

namespace Complex

/-- **A root field on the state disc.**
For real numbers $M$, $\delta$ and $m$ and a complex number $w$, set

$$F(w) = M\left(\frac{1 + w/\delta}{2}\right)^{1/m},$$

where the power is Mathlib's principal complex power: $u^{1/m} = \exp(\operatorname{Log}(u)/m)$
with the principal logarithm for $u \ne 0$, and $0^{1/m} = 0$ when $1/m \ne 0$. In Lean a
quotient by $0$ is $0$, so for $\delta = 0$ the field is the constant $M (1/2)^{1/m}$, and for
$m = 0$ the exponent $1/m$ is $0$, so the field is the constant $M$. For $\delta > 0$ and
$|w| < \delta$, the base $u = (1 + w/\delta)/2$ has positive real part, so it is not $0$ and the
power is $\exp(\operatorname{Log}(u)/m)$.

Source: introduced here, for any real $M$, $\delta$ and $m$ and every $w \in \mathbb{C}$, as the
field of the differential equation in the example that follows Theorem 4.1 of [G. Teschl,
*Ordinary Differential Equations and Dynamical Systems* (§4.1, p. 113)][teschl2012ode], which is
given there for $M, \delta > 0$ and $m > 1$, on the disc $|w| < \delta$; the source does not name
the branch of the power, and the principal branch is chosen here. -/
noncomputable def rootPowerField (M δ m : ℝ) (w : ℂ) : ℂ :=
  (M : ℂ) * ((1 + w / δ) / 2) ^ ((1 : ℂ) / m)

/-- **Solution of the initial value problem of the root field.**
For real numbers $M$, $\delta$ and $m$, let $F$ be the root field
$F(w) = M((1 + w/\delta)/2)^{1/m}$ (`rootPowerField`). A map $w : \mathbb{C} \to \mathbb{C}$
solves the initial value problem $w'(z) = F(w(z))$, $w(0) = 0$, on a set $U \subseteq \mathbb{C}$
when $w(0) = 0$ and, at every $z \in U$, the value $w(z)$ lies in the disc $|w| < \delta$ and $w$
has the complex derivative $F(w(z))$ at $z$. The independent variable $z$ and the derivative are
complex. The set $U$ is arbitrary; the equation is posed on it, and for an open set $U$
containing $0$ this is a solution near $z = 0$.

Source: introduced here, for any real $M$, $\delta$ and $m$ and any set $U$, as the equation, with
its value at $0$, in the example that follows Theorem 4.1 of [G. Teschl, *Ordinary Differential
Equations and Dynamical Systems* (§4.1, p. 113)][teschl2012ode], which is posed there for
$M, \delta > 0$ and $m > 1$, with the field on the disc $|w| < \delta$ and the value $w(0) = 0$ at
$z = 0$. -/
def IsRootPowerSolution (M δ m : ℝ) (U : Set ℂ) (w : ℂ → ℂ) : Prop :=
  w 0 = 0 ∧ ∀ z ∈ U, w z ∈ ball (0 : ℂ) δ ∧ HasDerivAt w (rootPowerField M δ m (w z)) z

end Complex
