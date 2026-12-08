/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integral CE coefficient coinvariants with nontrivial action

The abelian integral Lie algebra acts on lifted integers by twice the
ordinary scalar product. This action is nonzero. Its degree-zero CE
classes kill the even action values, while reduction modulo two gives
an actual universal homology detector for a nonzero class. Native
coefficient endomorphisms act on those actual classes and coinvariants.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg

namespace IntegralActionCoinvariantsTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev M := ULift.{0} ℤ

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L M where
  bracket x m := ULift.up (2 * x * m.down)
  add_lie x y m := by apply ULift.ext; change 2 * (x + y) * m.down = _; ring
  lie_add x m n := by apply ULift.ext; change 2 * x * (m.down + n.down) = _; ring
  leibniz_lie x y m := by
    apply ULift.ext
    change 2 * x * (2 * y * m.down) = 2 * ⁅x, y⁆ * m.down + 2 * y * (2 * x * m.down)
    rw [bracket_zero]
    ring

local instance : LieModule ℤ L M where
  smul_lie r x m := by apply ULift.ext; change 2 * (r * x) * m.down = _; ring
  lie_smul r x m := by apply ULift.ext; change 2 * x * (r * m.down) = _; ring

private def oneM : M := ULift.up 1
private def twoM : M := ULift.up 2
private abbrev C := coefficientComplex ℤ L M
private abbrev class := CoefficientHomologyZero.classOf ℤ L M

private def reduction : M →ₗ[ℤ] ZMod 2 where
  toFun m := m.down
  map_add' a b := by simp
  map_smul' r m := by simp [Int.cast_mul, zsmul_eq_mul]

private theorem reduction_action (x : L) (m : M) : reduction ⁅x, m⁆ = 0 := by
  change ((2 * x * m.down : ℤ) : ZMod 2) = 0
  simp only [Int.cast_mul]
  norm_num

private def detector : C.homology 0 →ₗ[ℤ] ZMod 2 :=
  CoefficientHomologyZero.desc ℤ L M (ZMod 2) reduction reduction_action

private def scale (a : ℤ) : M →ₗ⁅ℤ,L⁆ M where
  toLinearMap := a • LinearMap.id
  map_lie' x m := by
    apply ULift.ext
    change a * (2 * x * m.down) = 2 * x * (a * m.down)
    ring

example : ⁅(1 : L), oneM⁆ = twoM := by apply ULift.ext; norm_num [oneM, twoM]

example : ⁅(1 : L), oneM⁆ ≠ 0 := by
  intro h
  have hd := congrArg ULift.down h
  norm_num [oneM] at hd

example : class twoM = 0 := by
  have h := CoefficientHomologyZero.classOf_lie ℤ L M 1 oneM
  simpa only [oneM, twoM] using h

example : detector (class oneM) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [reduction, oneM]

example : class oneM ≠ 0 := by
  intro h
  have hd := congrArg detector h
  rw [CoefficientHomologyZero.desc_classOf, map_zero] at hd
  norm_num [reduction, oneM] at hd

example : CoefficientHomologyZero.coinvariantsEquiv ℤ L M (class oneM) =
    (CoefficientHomologyZero.actionSpan ℤ L M).mkQ oneM :=
  CoefficientHomologyZero.coinvariantsEquiv_classOf ℤ L M oneM

example : HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M (scale 3)) 0
    (class oneM) = class ((3 : ℤ) • oneM) := by
  rw [CoefficientHomologyZero.classOf_naturality]
  rfl

example : detector (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M (scale 3)) 0
    (class oneM)) = 1 := by
  rw [CoefficientHomologyZero.classOf_naturality, CoefficientHomologyZero.desc_classOf]
  norm_num [reduction, scale, oneM]

end IntegralActionCoinvariantsTests
