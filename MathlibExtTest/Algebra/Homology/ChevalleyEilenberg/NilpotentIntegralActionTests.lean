/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroActionCriteria
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroRightExact
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroTrivial
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Nilpotent integral coefficient action and actual CE coinvariants

An integral Lie generator acts on a two-coordinate coefficient module
by sending the second coordinate to twice the first. This actual action
is nonzero and square zero. Native H₀ classes retain a nonzero torsion
first-coordinate class and a nonzero free second-coordinate class.
A nonidentity coefficient shear induces the identity on actual H₀,
because its added first-coordinate value is an actual Lie action.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg

namespace NilpotentIntegralActionTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev M := ULift.{0} (ℤ × ℤ)

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L M where
  bracket x m := ULift.up (2 * x * m.down.2, 0)
  add_lie x y m := by apply ULift.ext; ext <;> simp only <;> ring
  lie_add x m n := by apply ULift.ext; ext <;> simp only <;> ring
  leibniz_lie x y m := by apply ULift.ext; ext <;> simp [bracket_zero]

local instance : LieModule ℤ L M where
  smul_lie r x m := by apply ULift.ext; ext <;> simp only <;> ring
  lie_smul r x m := by apply ULift.ext; ext <;> simp only <;> ring

private def x : M := ULift.up (1, 0)
private def y : M := ULift.up (0, 1)
private def twiceX : M := ULift.up (2, 0)
private abbrev C := coefficientComplex ℤ L M
private abbrev class := CoefficientHomologyZero.classOf ℤ L M

private def torsionCoordinate : M →ₗ[ℤ] ZMod 2 where
  toFun m := m.down.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Int.cast_mul, zsmul_eq_mul]

private def freeCoordinate : M →ₗ[ℤ] ℤ where
  toFun m := m.down.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem torsionCoordinate_action (a : L) (m : M) : torsionCoordinate ⁅a, m⁆ = 0 := by
  change ((2 * a * m.down.2 : ℤ) : ZMod 2) = 0
  simp only [Int.cast_mul]
  norm_num

private theorem freeCoordinate_action (a : L) (m : M) : freeCoordinate ⁅a, m⁆ = 0 := rfl

private def readTorsion : C.homology 0 →ₗ[ℤ] ZMod 2 :=
  CoefficientHomologyZero.desc ℤ L M (ZMod 2) torsionCoordinate torsionCoordinate_action

private def readFree : C.homology 0 →ₗ[ℤ] ℤ :=
  CoefficientHomologyZero.desc ℤ L M ℤ freeCoordinate freeCoordinate_action

private def shear : M →ₗ⁅ℤ,L⁆ M where
  toLinearMap :=
    { toFun m := ULift.up (m.down.1 + 2 * m.down.2, m.down.2)
      map_add' a b := by apply ULift.ext; ext <;> simp only <;> ring
      map_smul' r m := by apply ULift.ext; ext <;> simp only <;> ring }
  map_lie' a m := by apply ULift.ext; ext <;> simp only <;> ring

private theorem shear_eq_add_action (m : M) : shear m = m + ⁅(1 : L), m⁆ := by
  apply ULift.ext
  ext <;> simp only <;> ring

private theorem shear_class (m : M) : class (shear m) = class m := by
  rw [shear_eq_add_action, map_add, CoefficientHomologyZero.classOf_lie, add_zero]

private theorem native_shear_homology_eq_id :
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M shear) 0).hom = LinearMap.id := by
  apply CoefficientHomologyZero.homology_ext ℤ L M (C.homology 0)
  intro m
  rw [CoefficientHomologyZero.classOf_naturality, shear_class]
  rfl

example : ⁅(1 : L), y⁆ = twiceX := by apply ULift.ext; norm_num [y, twiceX]

example : ⁅(1 : L), y⁆ ≠ 0 := by
  intro h
  have hd := congrArg (fun m : M => m.down.1) h
  norm_num [y] at hd

example : ⁅(1 : L), ⁅(1 : L), y⁆⁆ = 0 := rfl

example : class twiceX = 0 := by
  have h := CoefficientHomologyZero.classOf_lie ℤ L M 1 y
  simpa only [y, twiceX] using h

example : readTorsion (class x) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [torsionCoordinate, x]

example : class x ≠ 0 := by
  intro h
  have hr := congrArg readTorsion h
  rw [CoefficientHomologyZero.desc_classOf, map_zero] at hr
  norm_num [torsionCoordinate, x] at hr

example : readFree (class y) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  rfl

example : class y ≠ 0 := by
  intro h
  have hr := congrArg readFree h
  rw [CoefficientHomologyZero.desc_classOf, map_zero] at hr
  norm_num [freeCoordinate, y] at hr

example : shear y ≠ y := by
  intro h
  have hd := congrArg (fun m : M => m.down.1) h
  norm_num [shear, y] at hd

example : (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M shear) 0).hom = LinearMap.id :=
  native_shear_homology_eq_id

private abbrev T := TrivialLieModule ℤ L ℤ

private def inclusion : T →ₗ⁅ℤ,L⁆ M where
  toLinearMap :=
    { toFun a := ULift.up ((TrivialLieModule.equiv ℤ L ℤ) a, 0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_lie' a t := by
    apply ULift.ext
    ext <;> simp only [LieModule.IsTrivial.trivial, map_zero, mul_zero]

private def projection : M →ₗ⁅ℤ,L⁆ T where
  toLinearMap := (TrivialLieModule.equiv ℤ L ℤ).symm.toLinearMap.comp freeCoordinate
  map_lie' a m := by
    change (TrivialLieModule.equiv ℤ L ℤ).symm 0 = _
    rw [LieModule.IsTrivial.trivial, map_zero]

private theorem projection_surjective : Function.Surjective projection := by
  intro t
  refine ⟨ULift.up (0, (TrivialLieModule.equiv ℤ L ℤ) t), ?_⟩
  exact (TrivialLieModule.equiv ℤ L ℤ).symm_apply_apply t

private theorem coefficient_exact (m : M) : projection m = 0 ↔ ∃ t : T, inclusion t = m := by
  constructor
  · intro h
    have h2 : m.down.2 = 0 := by
      have ht := congrArg (TrivialLieModule.equiv ℤ L ℤ) h
      simpa only [projection, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, map_zero,
        freeCoordinate] using ht
    refine ⟨(TrivialLieModule.equiv ℤ L ℤ).symm m.down.1, ?_⟩
    apply ULift.ext
    ext
    · exact (TrivialLieModule.equiv ℤ L ℤ).apply_symm_apply m.down.1
    · exact h2.symm
  · rintro ⟨t, rfl⟩
    change (TrivialLieModule.equiv ℤ L ℤ).symm 0 = 0
    exact map_zero _

example : Function.Surjective
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M projection) 0) :=
  CoefficientHomologyZero.homologyMap_surjective ℤ L projection projection_surjective

example : HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M projection) 0
    (class x) = 0 := by
  rw [CoefficientHomologyZero.classOf_naturality]
  change CoefficientHomologyZero.classOf ℤ L T ((TrivialLieModule.equiv ℤ L ℤ).symm 0) = 0
  rw [map_zero, map_zero]

example : ∃ z : (coefficientComplex ℤ L T).homology 0,
    HomologicalComplex.homologyMap (coefficientComplexMap ℤ L T inclusion) 0 z = class x := by
  apply CoefficientHomologyZero.homologyMap_kernel_lift ℤ L inclusion projection
    coefficient_exact projection_surjective
  rw [CoefficientHomologyZero.classOf_naturality]
  change CoefficientHomologyZero.classOf ℤ L T ((TrivialLieModule.equiv ℤ L ℤ).symm 0) = 0
  rw [map_zero, map_zero]

example : CoefficientHomologyZero.trivialActionEquiv ℤ L T
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M projection) 0 (class y)) =
      (TrivialLieModule.equiv ℤ L ℤ).symm 1 := by
  rw [CoefficientHomologyZero.classOf_naturality,
    CoefficientHomologyZero.trivialActionEquiv_classOf]
  rfl

end NilpotentIntegralActionTests
