/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.NoTorsionDihedralGalRep

/-!
# Tests for no `p`-torsion over dihedral extensions, from surjectivity of `galRep`
-/

open WeierstrassCurve

#check @MetaMathlibExt.addOrderOf_ne_of_surjective_galRep
#check @MetaMathlibExt.addOrderOf_ne_of_surjective_galRep_of_finrank_eq_two

-- The curve `y² + y = x³ - x` (Cremona label `37a1`, discriminant `37`) is elliptic.
noncomputable instance : (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic :=
  ⟨by rw [isUnit_iff_ne_zero]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num⟩

-- For `37a1` and `p = 3`: if the mod `3` image is all of `GL₂(ℤ/3ℤ)`, no point of order `3` over
-- a Galois extension `F` whose Galois group has a commutative subgroup of index at most `2`.
example (hρ : Function.Surjective (MetaMathlibExt.galRep ⟨0, 0, 1, -1, 0⟩ 3))
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [DecidableEq F] (A : Subgroup Gal(F/ℚ)) [IsMulCommutative A] (hA : A.index ≤ 2)
    (P : Affine.Point ((⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).baseChange F)) :
    addOrderOf P ≠ 3 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  MetaMathlibExt.addOrderOf_ne_of_surjective_galRep _ (by decide) hρ F A hA P

-- The quadratic case, for `37a1` and `p = 5`.
example (hρ : Function.Surjective (MetaMathlibExt.galRep ⟨0, 0, 1, -1, 0⟩ 5))
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) (hF : Module.finrank ℚ F = 2)
    [DecidableEq F] (P : Affine.Point ((⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).baseChange F)) :
    addOrderOf P ≠ 5 :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  MetaMathlibExt.addOrderOf_ne_of_surjective_galRep_of_finrank_eq_two _ (by decide) hρ F hF P
