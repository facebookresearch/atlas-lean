/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizerShortNF
import Mathlib.FieldTheory.IsAlgClosed.Basic

open WeierstrassCurve

#check @WeierstrassCurve.mem_stabilizer_iff_of_isShortNF
#check @WeierstrassCurve.stabilizerAddEquiv_some_of_isShortNF
#check @WeierstrassCurve.stabilizerRootIndex
#check @WeierstrassCurve.pow_four_and_pow_six_iff_mem_rootsOfUnity
#check @WeierstrassCurve.stabilizerToRootsOfUnity
#check @WeierstrassCurve.stabilizerMulEquivRootsOfUnity
#check @WeierstrassCurve.stabilizerMulEquivRootsOfUnity_apply
#check @WeierstrassCurve.natCard_stabilizer_of_isSepClosed

open scoped Classical in
/-- Over an algebraically closed field with `2 ≠ 0` and `3 ≠ 0`, an elliptic curve in short normal
form is fixed by `6`, `4` or `2` variable changes, according to its `j`-invariant. -/
example {F : Type*} [Field F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsShortNF] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (MulAction.stabilizer (VariableChange F) W) =
      if W.j = 0 then 6 else if W.j = 1728 then 4 else 2 := by
  rw [natCard_stabilizer_of_isSepClosed W h2 h3, stabilizerRootIndex]

/-- Over a field with `2 ≠ 0` and `3 ≠ 0`, a variable change fixing a short Weierstrass curve has
`r = s = t = 0`. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (C : VariableChange F) (hC : C • W = W) : C.r = 0 ∧ C.s = 0 ∧ C.t = 0 := by
  obtain ⟨hr, hs, ht, -⟩ :=
    (mem_stabilizer_iff_of_isShortNF W h2 h3 C).mp (MulAction.mem_stabilizer_iff.mpr hC)
  exact ⟨hr, hs, ht⟩

/-- Over a field with `2 ≠ 0` and `3 ≠ 0`, `(-1, 0, 0, 0)` fixes every short Weierstrass curve. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : (⟨-1, 0, 0, 0⟩ : VariableChange F) • W = W :=
  MulAction.mem_stabilizer_iff.mp <| (mem_stabilizer_iff_of_isShortNF W h2 h3 _).mpr
    ⟨rfl, rfl, rfl, by norm_num, by norm_num⟩
