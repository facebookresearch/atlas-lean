/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Weak Mordell–Weil theorem for elliptic curves

For an elliptic curve over a number field and an integer `n ≥ 2`, the quotient of the group of
rational points by the image of multiplication by `n` is finite. It follows from the Mordell–Weil
theorem: the group is finitely generated, so that image has finite index.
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
public theorem weakMordellWeil {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℤ) (hn : 2 ≤ n) :
    Finite (WeierstrassCurve.Projective.Point W ⧸
      (zsmulAddGroupHom (α := WeierstrassCurve.Projective.Point W) n).range) := by
  have := MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil W
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  have hm : m ≠ 0 := by omega
  have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg
    (WeierstrassCurve.Projective.Point W) hm
  have heq : (zsmulAddGroupHom (α := WeierstrassCurve.Projective.Point W) (m : ℤ)).range =
      (nsmulAddMonoidHom (α := WeierstrassCurve.Projective.Point W) m).range := by
    ext x
    simp [natCast_zsmul]
  rw [heq]
  infer_instance

end MathlibExt.NumberTheory.WeakMordellWeilWanted
