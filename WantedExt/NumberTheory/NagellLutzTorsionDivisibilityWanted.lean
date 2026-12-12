/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement

namespace MetaMathlibExt

@[expose] public section

/-- **Nagell–Lutz divisibility for torsion points.** Let $E : y^2 = x^3 + Ax + B$ be an
elliptic curve over $\mathbb{Q}$ with $A, B \in \mathbb{Z}$, so that $D = 4A^3 + 27B^2 \ne 0$
and the discriminant is $\Delta = -16D \ne 0$ (both encoded by `[W.IsElliptic]`). If
$P = (x, y) \in E(\mathbb{Q})$ is an affine point of finite order (hence $P \ne O$), then
$y = 0$ holds if and only if $2P = O$, and either $y = 0$ or $y \in \mathbb{Z}$ with
$y^2 \mid D$ and $y^2 \mid -16D = \Delta$.

Source: Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer,
2009, Chapter VIII, §7, Theorem VIII.7.1 and Corollary VIII.7.2, pp. 240–241,
doi:10.1007/978-0-387-09494-6. Also called the Lutz–Nagell theorem. -/
public theorem_wanted nagell_lutz_torsion_eq_zero_or_sq_dvd
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A B : ℤ) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = A) (h₆ : W.a₆ = B)
    (x y : ℚ) (h : W.toAffine.Nonsingular x y)
    (ht : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h)) :
    (y = 0 ↔ (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0) ∧
      (y = 0 ∨ ∃ n : ℤ, y = n ∧ n ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
        n ^ 2 ∣ -16 * (4 * A ^ 3 + 27 * B ^ 2))

end

end MetaMathlibExt
