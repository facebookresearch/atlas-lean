/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Normalized pendulum energy on the cylinder

The state of the pendulum records an angle and an angular velocity.

## i. Overview

Measure the angle from the downward vertical. Using `Real.Angle` identifies positions a whole
number of turns apart, so the energy depends only on the point of the phase cylinder.

## ii. Key results

* `normalizedEnergy` gives the energy at a phase point.
* `normalizedEnergyLevel` collects the phase points with a prescribed energy.

## iii. Table of contents

* A. Energy and level sets

## iv. References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§6.7, pp. 203–204, (6.43)–(6.45) and (6.48))][teschl2012ode].

## A. Energy and level sets
-/

@[expose] public section

namespace ClassicalMechanics.SimplePendulum

/-- For the undriven, undamped pendulum $\ddot\theta = -\sin\theta$, a phase point $(q,v)$
consists of an angle $q = [\theta] \in \mathbb R/(2\pi\mathbb Z)$ and an angular velocity
$v = \dot\theta \in \mathbb R$. Taking the potential to be zero at the hanging position,
the normalized energy is $H(q,v) = v^2/2 + 1 - \cos\theta$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§6.7, pp. 203–204, (6.43)–(6.45) and the discussion of (6.48))][teschl2012ode]. -/
noncomputable def normalizedEnergy (p : Real.Angle × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + (1 - p.1.cos)

/-- For $E \in \mathbb R$, the energy level $H^{-1}(E)$ of the normalized pendulum consists of
the phase points $([\theta],v)$ on the cylinder $(\mathbb R/(2\pi\mathbb Z)) \times \mathbb R$
such that $v^2/2 + 1 - \cos\theta = E$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§6.7, pp. 203–204, (6.43)–(6.45) and the discussion of (6.48))][teschl2012ode]. -/
def normalizedEnergyLevel (E : ℝ) : Set (Real.Angle × ℝ) :=
  {p | normalizedEnergy p = E}

end ClassicalMechanics.SimplePendulum
