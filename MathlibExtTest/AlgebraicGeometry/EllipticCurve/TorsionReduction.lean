/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReduction

open WeierstrassCurve WeierstrassCurve.Affine

#check @MetaMathlibExt.x_mem_valuationSubring_of_nsmul_eq_zero
#check @MetaMathlibExt.y_mem_valuationSubring_of_x_mem
#check @WeierstrassCurve.IsGoodModel
#check @WeierstrassCurve.IsGoodModel.model
#check @WeierstrassCurve.IsGoodModel.model_map
#check @WeierstrassCurve.IsGoodModel.y_mem
#check @WeierstrassCurve.IsGoodModel.nonsingular_reduce
#check @WeierstrassCurve.IsGoodModel.reducePoint
#check @WeierstrassCurve.IsGoodModel.reducePoint_zero
#check @WeierstrassCurve.IsGoodModel.reducePoint_some
#check @WeierstrassCurve.IsGoodModel.reducePoint_some_of_not_mem
#check @WeierstrassCurve.IsGoodModel.reducePoint_add
#check @WeierstrassCurve.IsGoodModel.reduceTorsion
#check @WeierstrassCurve.IsGoodModel.coe_reduceTorsion
#check @WeierstrassCurve.IsGoodModel.reduceTorsion_injective

-- An `n`-torsion point, `n` a unit of `O`, that reduces to `0` is `0`.
example {F K k L : Type*} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra k L]
    [DecidableEq K] [DecidableEq L] {O : ValuationSubring K} {W : WeierstrassCurve F}
    (hW : W.IsGoodModel O) {Er : WeierstrassCurve k} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) {n : ℕ} (hn : (n : K) ∉ O.nonunits)
    (P : Submodule.torsionBy ℤ (W⁄K).Point n) (h : hW.reducePoint hρ P = 0) : P = 0 := by
  refine IsGoodModel.reduceTorsion_injective hρ hn ?_
  rw [map_zero]
  exact Subtype.ext ((IsGoodModel.coe_reduceTorsion hρ hn P).trans h)

-- The reduction of the sum of two `n`-torsion points.
example {F K k L : Type*} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra k L]
    [DecidableEq K] [DecidableEq L] {O : ValuationSubring K} {W : WeierstrassCurve F}
    (hW : W.IsGoodModel O) {Er : WeierstrassCurve k} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) {n : ℕ} (hn : (n : K) ∉ O.nonunits)
    (P Q : Submodule.torsionBy ℤ (W⁄K).Point n) :
    hW.reducePoint hρ (P + Q : (W⁄K).Point) =
      hW.reducePoint hρ (P : (W⁄K).Point) + hW.reducePoint hρ (Q : (W⁄K).Point) :=
  IsGoodModel.reducePoint_add hρ hn P.2 Q.2
