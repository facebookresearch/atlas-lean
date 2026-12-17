/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import MathlibExt.Geometry.LimitingHodgeStructures

/-!
# Herglotz–Nevanlinna functions

A Herglotz–Nevanlinna function is holomorphic on the upper half-plane and takes values in the
upper half-plane. This module defines the predicate for functions `ℂ → ℂ`, of which only the
values on the upper half-plane matter.

## Main definitions

* `IsHerglotzNevanlinna F`: at every point of the upper half-plane, `F` is complex differentiable
  and its value has positive imaginary part.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§3.4, p. 119)][teschl2014mathematical]
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

open MathlibExt.Geometry.LimitingHodgeStructures

/-- **Herglotz–Nevanlinna functions on the upper half-plane.** Write
$\mathbb C_+ = \{z \in \mathbb C : \operatorname{Im} z > 0\}$ for the upper half-plane, here
`upperHalfPlane`, whose points are the complex numbers `z.1` with positive imaginary part. In the
strict upper-half-plane convention, a function $F : \mathbb C \to \mathbb C$ counts as a
Herglotz–Nevanlinna function when, at every point $z$ of $\mathbb C_+$, it is complex
differentiable, that is, it has a complex-linear derivative $F'$ there (`HasFDerivAt F F' z`), and
$\operatorname{Im} F(z) > 0$. So $F$ is holomorphic on $\mathbb C_+$ and maps $\mathbb C_+$ into
itself; its values off $\mathbb C_+$ play no role.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(§3.4, p. 119)][teschl2014mathematical], stated there for holomorphic functions from $\mathbb C_+$
to $\mathbb C_+$. -/
def IsHerglotzNevanlinna (F : ℂ → ℂ) : Prop :=
  ∀ z : upperHalfPlane, (∃ F' : ℂ →L[ℂ] ℂ, HasFDerivAt F F' z.1) ∧ 0 < (F z.1).im

end MathlibExt.Analysis.Complex
