/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Mordell–Weil rank of an elliptic curve

The Mordell–Weil rank is the dimension over `ℚ` of the rationalized group of rational points.
We use a cardinal so the definition makes sense without any finite-generation hypothesis.

Over a number field, the Mordell–Weil theorem gives finite generation, and the structure theorem
for finitely generated abelian groups gives a decomposition of the point group into its finite
torsion subgroup and a free abelian group. Tensoring with `ℚ` kills the torsion and preserves the
number of free generators. Finite generation over number fields is background, not proved here.

## References

* Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth
  problem over rings of algebraic integers*, ANTS V (2002), §2 before Theorem 1,
  [arXiv:math/0204001](https://arxiv.org/abs/math/0204001).
* Jochen Koenigsmann, *Undecidability in number theory*, §5.1, footnote 6, p. 38 of
  [arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1).
-/

@[expose] public section

open Module
open scoped TensorProduct

universe u v

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq K]

/-- The Mordell–Weil rank of the elliptic curve `W` over `K`: the `ℚ`-dimension of its
rationalized group of `K`-rational points, including the point at infinity. The rational scalar
factor is written on the left to use Mathlib's scalar extension convention. Swapping the factors
identifies this with `W.toAffine.Point ⊗[ℤ] ℚ` with scalars acting on the right factor. -/
noncomputable def mordellWeilRank (W : WeierstrassCurve K) [W.IsElliptic] : Cardinal.{u} :=
  Module.rank ℚ (ℚ ⊗[ℤ] W.toAffine.Point)

variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- Rationalization preserves the `ℤ`-rank of the point group, even in the presence of torsion. -/
lemma mordellWeilRank_eq_rank_int : W.mordellWeilRank = Module.rank ℤ W.toAffine.Point := by
  let : FaithfulSMul ℤ ℚ :=
    (faithfulSMul_iff_algebraMap_injective ℤ ℚ).mpr Int.cast_injective
  have h : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ W.toAffine.Point 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl ℚ _) (fun _ ↦ rfl)
  exact h.rank_eq

/-- For a finitely generated point group, the cardinal rank is the natural-number `ℤ`-rank. -/
lemma mordellWeilRank_eq_finrank_int [Module.Finite ℤ W.toAffine.Point] :
    W.mordellWeilRank = (Module.finrank ℤ W.toAffine.Point : Cardinal.{u}) := by
  rw [W.mordellWeilRank_eq_rank_int, finrank_eq_rank]

/-- The Mordell–Weil rank is zero exactly when every rational point has finite additive order. -/
lemma mordellWeilRank_eq_zero_iff :
    W.mordellWeilRank = 0 ↔ ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
  rw [W.mordellWeilRank_eq_rank_int, _root_.rank_eq_zero_iff]
  exact forall_congr' fun P ↦ (isOfFinAddOrder_iff_zsmul_eq_zero (x := P)).symm

/-- The Mordell–Weil rank is at least one exactly when some rational point has infinite order. -/
lemma one_le_mordellWeilRank_iff :
    1 ≤ W.mordellWeilRank ↔ ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P := by
  rw [Cardinal.one_le_iff_ne_zero, ne_eq, W.mordellWeilRank_eq_zero_iff, not_forall]

/-- Extending the field cannot decrease the Mordell–Weil rank. The curve on the right is
`W.baseChange L`, written as the map along `algebraMap K L`. The cardinal lifts allow the two fields
to live in different universes. -/
lemma lift_mordellWeilRank_le_baseChange (L : Type v) [Field L] [DecidableEq L] [Algebra K L] :
    Cardinal.lift.{v} W.mordellWeilRank ≤
      Cardinal.lift.{u} (W.map (algebraMap K L)).mordellWeilRank := by
  rw [W.mordellWeilRank_eq_rank_int, (W.map (algebraMap K L)).mordellWeilRank_eq_rank_int]
  let f : W.toAffine.Point →+ (W.map (algebraMap K L)).toAffine.Point :=
    Affine.Point.map (W' := W.toAffine) (Algebra.ofId K L)
  have hf : Function.Injective f :=
    Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId K L)
  exact f.toIntLinearMap.lift_rank_le_of_injective hf

end WeierstrassCurve
