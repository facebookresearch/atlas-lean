/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil

/-!
# Weak Mordell–Weil theorem for elliptic curves
-/

@[expose] public section

namespace MathlibExt.NumberTheory.WeakMordellWeilWanted

/-- **Weak Mordell–Weil theorem for elliptic curves.** For an elliptic curve `W` over a
number field `K` and an integer `n ≥ 2`, the quotient of `W(K)` by the subgroup
`nW(K) = {n • P | P ∈ W(K)}` is finite. Rational points are represented by projective
points, including the point at infinity.

Source: Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106,
Springer, 2009, Chapter VIII, Theorem VIII.1.1, p. 208, and Chapter X, proof of
Theorem X.4.2(b), p. 333. DOI: https://doi.org/10.1007/978-0-387-09494-6. -/
public theorem_wanted weakMordellWeil {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℤ) (hn : 2 ≤ n) :
    Finite (WeierstrassCurve.Projective.Point W ⧸
      (zsmulAddGroupHom (α := WeierstrassCurve.Projective.Point W) n).range)

end MathlibExt.NumberTheory.WeakMordellWeilWanted
