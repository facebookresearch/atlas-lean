/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathlibExt.AlgebraicGeometry.EllipticCurve.TateModuleRank

open WeierstrassCurve

#check @WeierstrassCurve.nonempty_basis_tateModule
#check @WeierstrassCurve.free_tateModule
#check @WeierstrassCurve.finite_tateModule
#check @WeierstrassCurve.finrank_tateModule
#check @WeierstrassCurve.finrank_rationalTateModule

/-- Over an algebraically closed field of characteristic zero, every `ℓ`-adic Tate module of an
elliptic curve has rank `2` over `ℤ_[ℓ]`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W K).Point) = 2 :=
  finrank_tateModule W ℓ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)

/-- In characteristic `3`, the `2`-adic rational Tate module of an elliptic curve over `ZMod 3`,
taken over an algebraic closure of `ZMod 3`, has dimension `2` over `ℚ_[2]`. -/
example [DecidableEq (AlgebraicClosure (ZMod 3))] (W : WeierstrassCurve (ZMod 3))
    [W.IsElliptic] :
    Module.finrank ℚ_[2]
      (TateModule.RationalTateModule 2 (Affine.baseChange W (AlgebraicClosure (ZMod 3))).Point) =
        2 :=
  finrank_rationalTateModule W 2 (by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 3)) 3]
    decide)

/-- The basis of the `5`-adic Tate module of an elliptic curve over an algebraically closed field
of characteristic zero gives the `ℤ_[5]`-module structure `ℤ_[5] × ℤ_[5]`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] [Fact (Nat.Prime 5)] :
    Nonempty ((Fin 2 → ℤ_[5]) ≃ₗ[ℤ_[5]] TateModule 5 (Affine.baseChange W K).Point) :=
  (nonempty_basis_tateModule W 5 (by norm_num)).map fun b => b.equivFun.symm
