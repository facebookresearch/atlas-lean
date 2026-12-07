/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CyclicCoefficientLowDegree
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroDesc
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Native first coefficient homology with torsion and nontrivial action

The integral Lie generator acts on lifted `ZMod 4` coefficients by
multiplication by two. The action is nonzero. Its actual H₁ contains
a nonzero order-two invariant class, whereas the acted-on coefficient
one is not a one-cycle. H₀ has its own nonzero quotient class. A
nonidentity multiplication-by-three coefficient map induces identity H₁.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace TorsionFirstHomologyActionTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev M := ULift.{0} (ZMod 4)

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L M where
  bracket x m := ULift.up ((2 : ZMod 4) * (x : ZMod 4) * m.down)
  add_lie x y m := by apply ULift.ext; simp only [Int.cast_add]; ring
  lie_add x m n := by apply ULift.ext; change 2 * (x : ZMod 4) * (m.down + n.down) = _; ring
  leibniz_lie x y m := by
    apply ULift.ext
    change (2 : ZMod 4) * (x : ZMod 4) * (2 * (y : ZMod 4) * m.down) =
      2 * (⁅x, y⁆ : ZMod 4) * m.down +
        2 * (y : ZMod 4) * (2 * (x : ZMod 4) * m.down)
    rw [bracket_zero]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add]
    ring

local instance : LieModule ℤ L M where
  smul_lie r x m := by apply ULift.ext; simp only [Int.cast_mul, zsmul_eq_mul]; ring
  lie_smul r x m := by apply ULift.ext; simp only [zsmul_eq_mul]; ring

private def oneM : M := ULift.up 1
private def twoM : M := ULift.up 2
private abbrev C := coefficientComplex ℤ L M
private def e : ℤ ≃ₗ[ℤ] L := LinearEquiv.refl ℤ ℤ

private def invariantTwo : LieModule.maxTrivSubmodule ℤ L M :=
  ⟨twoM, fun x => by
    apply ULift.ext
    change (2 : ZMod 4) * (x : ZMod 4) * 2 = 0
    calc
      (2 : ZMod 4) * (x : ZMod 4) * 2 = (4 : ZMod 4) * (x : ZMod 4) := by ring
      _ = 0 := by norm_num⟩

private def h₁ : C.homology 1 :=
  CoefficientHomologyOne.classOf ℤ L M 1 twoM (invariantTwo.property 1)

private def readInvariant : C.homology 1 →ₗ[ℤ] ZMod 4 :=
  (ULift.moduleEquiv : M ≃ₗ[ℤ] ZMod 4).toLinearMap.comp
    ((LieModule.maxTrivSubmodule ℤ L M).toSubmodule.subtype.comp
      (CoefficientHomologyOne.rankOneEquiv ℤ L M e).toLinearMap)

private theorem readInvariant_h₁ : readInvariant h₁ = 2 := by
  change (CoefficientHomologyOne.rankOneEquiv ℤ L M e
    (CoefficientHomologyOne.classOf ℤ L M (e 1) invariantTwo _)).val.down = 2
  rw [CoefficientHomologyOne.rankOneEquiv_classOf]
  rfl

private def reduction : M →ₗ[ℤ] ZMod 2 where
  toFun m := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) m.down
  map_add' m n := map_add _ _ _
  map_smul' r m := by
    change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (r • m.down) = _
    simp only [map_zsmul]
    rfl

private theorem reduction_action (x : L) (m : M) : reduction ⁅x, m⁆ = 0 := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
    ((2 : ZMod 4) * (x : ZMod 4) * m.down) = 0
  simp

private def readQuotient : C.homology 0 →ₗ[ℤ] ZMod 2 :=
  CoefficientHomologyZero.desc ℤ L M (ZMod 2) reduction reduction_action

private def triple : M →ₗ⁅ℤ,L⁆ M where
  toLinearMap := (3 : ℤ) • LinearMap.id
  map_lie' x m := by apply ULift.ext; simp only [zsmul_eq_mul]; ring

private theorem triple_invariant (m : LieModule.maxTrivSubmodule ℤ L M) : triple m = m := by
  have h := congrArg ULift.down (m.property 1)
  change (2 : ZMod 4) * m.val.down = 0 at h
  apply ULift.ext
  change (3 : ZMod 4) * m.val.down = m.val.down
  calc
    (3 : ZMod 4) * m.val.down = (2 + 1) * m.val.down := by norm_num
    _ = m.val.down := by rw [add_mul, h, one_mul, zero_add]

example : ⁅(1 : L), oneM⁆ = twoM := by apply ULift.ext; norm_num [oneM, twoM]

example : ⁅(1 : L), oneM⁆ ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  norm_num [oneM] at h'

example : ⁅(1 : L), twoM⁆ = 0 := invariantTwo.property 1

example : readInvariant h₁ = 2 := readInvariant_h₁

example : h₁ ≠ 0 := by
  intro h
  have h' := congrArg readInvariant h
  rw [readInvariant_h₁, map_zero] at h'
  norm_num at h'

example : (2 : ℤ) • h₁ = 0 := by
  apply (CoefficientHomologyOne.rankOneEquiv ℤ L M e).injective
  change (2 : ℤ) • CoefficientHomologyOne.rankOneEquiv ℤ L M e h₁ = 0
  change (2 : ℤ) • CoefficientHomologyOne.rankOneEquiv ℤ L M e
    (CoefficientHomologyOne.classOf ℤ L M (e 1) invariantTwo _) = 0
  rw [CoefficientHomologyOne.rankOneEquiv_classOf]
  apply Subtype.ext
  apply ULift.ext
  norm_num [invariantTwo, twoM, zsmul_eq_mul]

example : C.d 1 0 (HomologyOne.generator ℤ L 1 ⊗ₜ[ℤ] oneM) ≠ 0 := by
  intro h
  have h' := congrArg (fun p => (CoefficientHomologyZero.zeroEquiv ℤ L M p).down) h
  rw [coefficientComplex_d_succ, CoefficientHomologyZero.differential_action] at h'
  norm_num [oneM] at h'

example : readQuotient (CoefficientHomologyZero.classOf ℤ L M oneM) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [reduction, oneM]

example : CoefficientHomologyZero.classOf ℤ L M twoM = 0 := by
  have h := CoefficientHomologyZero.classOf_lie ℤ L M 1 oneM
  simpa [oneM, twoM] using h

example : triple oneM ≠ oneM := by
  intro h
  have h' := congrArg ULift.down h
  norm_num [triple, oneM, zsmul_eq_mul] at h'

example (z : C.homology 1) :
    HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M triple) 1 z = z := by
  apply (CoefficientHomologyOne.rankOneEquiv ℤ L M e).injective
  rw [CoefficientHomologyOne.rankOneEquiv_naturality]
  apply Subtype.ext
  exact triple_invariant _

end TorsionFirstHomologyActionTests
