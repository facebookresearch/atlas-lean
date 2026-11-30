/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.CyclicSubgroupsOfPrimePowerTorsion

open WeierstrassCurve

#check @WeierstrassCurve.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi

/-- Over an algebraically closed field of characteristic zero, an elliptic curve has `ψ(2) = 3`
cyclic subgroups of order `2`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point //
      IsAddCyclic H ∧ Nat.card H = 2 ^ 1} = 3 := by
  rw [natCard_isAddCyclic_addSubgroup_eq_dedekindPsi W Nat.prime_two (by norm_num) one_pos,
    ArithmeticFunction.dedekindPsi_prime_pow Nat.prime_two one_pos]
  norm_num

/-- ... and `ψ(9) = 12` cyclic subgroups of order `9`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point //
      IsAddCyclic H ∧ Nat.card H = 3 ^ 2} = 12 := by
  rw [natCard_isAddCyclic_addSubgroup_eq_dedekindPsi W Nat.prime_three (by norm_num) two_pos,
    ArithmeticFunction.dedekindPsi_prime_pow Nat.prime_three two_pos]
  norm_num
