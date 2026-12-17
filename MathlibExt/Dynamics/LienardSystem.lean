/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The planar Liénard system

`lienardField f _hf _h0` is the vector field $(x, y) \mapsto (y - f(x), -x)$ on the Euclidean
plane whose autonomous equation is the planar Liénard system with linear restoring term, for a
continuously differentiable $f$ with $f(0) = 0$.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

namespace MathlibExt.Dynamics.LienardSystem

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- **Planar Liénard system with linear restoring term.**
Let $f : \mathbb{R} \to \mathbb{R}$ be a continuously differentiable function such that
$f(0) = 0$. In the coordinates $(x, y)$ of the Euclidean plane $\mathbb{R}^2$, the planar
Liénard system is the autonomous equation
$$\dot x = y - f(x), \qquad \dot y = -x,$$
that is, $\dot p = F(p)$ for the vector field $F(x, y) = (y - f(x), -x)$ on $\mathbb{R}^2$; this
definition is $F$. Its formula uses neither hypothesis on $f$: they are kept as arguments so
that $F$ is defined for the functions the source considers.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.2, (7.26),
p. 216)][teschl2012ode]; the continuous differentiability of $f$ is the standing assumption of
§6.2, p. 188, on the vector field of an autonomous equation. -/
def lienardField (f : ℝ → ℝ) (_hf : ContDiffOn ℝ 1 f Set.univ) (_h0 : f 0 = 0) (p : Plane) :
    Plane :=
  !₂[p 1 - f (p 0), -p 0]

end MathlibExt.Dynamics.LienardSystem
