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
# Integral coefficient H₁ with a nonzero nilpotent action

The integral Lie generator acts on three coordinates by
`(a,b,c) ↦ (2b,3c,0)`. Its square is nonzero and its cube vanishes.
Actual native H₁ is the free first-coordinate invariant module.
H₀ instead has nonzero first- and second-coordinate torsion classes.
The actual nonzero coefficient action induces zero on native H₁.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace IntegralFirstHomologyActionTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev M := ULift.{0} (ℤ × ℤ × ℤ)

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L M where
  bracket x m := ULift.up (2 * x * m.down.2.1, 3 * x * m.down.2.2, 0)
  add_lie x y m := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_add x m n := by apply ULift.ext; ext <;> dsimp <;> ring
  leibniz_lie x y m := by
    apply ULift.ext
    change (2 * x * (3 * y * m.down.2.2), 3 * x * 0, 0) =
      (2 * ⁅x, y⁆ * m.down.2.1, 3 * ⁅x, y⁆ * m.down.2.2, 0) +
        (2 * y * (3 * x * m.down.2.2), 3 * y * 0, 0)
    rw [bracket_zero]
    ext <;> dsimp <;> ring

local instance : LieModule ℤ L M where
  smul_lie r x m := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_smul r x m := by apply ULift.ext; ext <;> dsimp <;> ring

private def a : M := ULift.up (1, 0, 0)
private def b : M := ULift.up (0, 1, 0)
private def c : M := ULift.up (0, 0, 1)
private abbrev C := coefficientComplex ℤ L M
private def e : ℤ ≃ₗ[ℤ] L := LinearEquiv.refl ℤ ℤ

private def invariant (n : ℤ) : LieModule.maxTrivSubmodule ℤ L M :=
  ⟨ULift.up (n, 0, 0), fun x => by apply ULift.ext; ext <;> simp⟩

private def invariantEquiv : LieModule.maxTrivSubmodule ℤ L M ≃ₗ[ℤ] ℤ where
  toFun m := m.val.down.1
  invFun := invariant
  left_inv m := by
    have h := congrArg ULift.down (m.property 1)
    change (2 * m.val.down.2.1, 3 * m.val.down.2.2, 0) = (0, 0, 0) at h
    have hb : m.val.down.2.1 = 0 := by
      have h₁ := congrArg Prod.fst h
      omega
    have hc : m.val.down.2.2 = 0 := by
      have h₂ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
      omega
    apply Subtype.ext
    apply ULift.ext
    ext <;> simp [invariant, hb, hc]
  right_inv n := rfl
  map_add' m n := rfl
  map_smul' r m := rfl

private def homologyEquiv : C.homology 1 ≃ₗ[ℤ] ℤ :=
  CoefficientHomologyOne.rankOneEquiv ℤ L M e ≪≫ₗ invariantEquiv

private def h₁ : C.homology 1 :=
  CoefficientHomologyOne.classOf ℤ L M 1 a (by apply ULift.ext; norm_num [a])

private theorem homologyEquiv_h₁ : homologyEquiv h₁ = 1 := by
  change invariantEquiv (CoefficientHomologyOne.rankOneEquiv ℤ L M e
    (CoefficientHomologyOne.classOf ℤ L M (e 1) (invariant 1) _)) = 1
  rw [CoefficientHomologyOne.rankOneEquiv_classOf]
  rfl

private def firstReduction : M →ₗ[ℤ] ZMod 2 where
  toFun m := m.down.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Int.cast_mul, zsmul_eq_mul]

private def secondReduction : M →ₗ[ℤ] ZMod 3 where
  toFun m := m.down.2.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Int.cast_mul, zsmul_eq_mul]

private theorem firstReduction_action (x : L) (m : M) : firstReduction ⁅x, m⁆ = 0 := by
  change ((2 * x * m.down.2.1 : ℤ) : ZMod 2) = 0
  simp only [Int.cast_mul]
  norm_num

private theorem secondReduction_action (x : L) (m : M) : secondReduction ⁅x, m⁆ = 0 := by
  change ((3 * x * m.down.2.2 : ℤ) : ZMod 3) = 0
  simp only [Int.cast_mul]
  norm_num

private def firstDetector : C.homology 0 →ₗ[ℤ] ZMod 2 :=
  CoefficientHomologyZero.desc ℤ L M (ZMod 2) firstReduction firstReduction_action

private def secondDetector : C.homology 0 →ₗ[ℤ] ZMod 3 :=
  CoefficientHomologyZero.desc ℤ L M (ZMod 3) secondReduction secondReduction_action

private def actionEnd : M →ₗ⁅ℤ,L⁆ M where
  toLinearMap := CoefficientHomologyOne.cyclicOperator ℤ L M e
  map_lie' x m := by
    apply ULift.ext
    change (2 * 1 * (3 * x * m.down.2.2), 3 * 1 * 0, 0) =
      (2 * x * (3 * 1 * m.down.2.2), 3 * x * 0, 0)
    ext <;> dsimp <;> ring

example : ⁅(1 : L), b⁆ = (2 : ℤ) • a := by
  apply ULift.ext
  ext <;> norm_num [a, b]

example : ⁅(1 : L), ⁅(1 : L), c⁆⁆ = (6 : ℤ) • a := by
  apply ULift.ext
  ext <;> norm_num [a, c]

example : ⁅(1 : L), ⁅(1 : L), c⁆⁆ ≠ 0 := by
  intro h
  have h₁ := congrArg (fun m : M => m.down.1) h
  norm_num [c] at h₁

example (m : M) : ⁅(1 : L), ⁅(1 : L), ⁅(1 : L), m⁆⁆⁆ = 0 := by
  apply ULift.ext
  ext <;> simp

example : homologyEquiv h₁ = 1 := homologyEquiv_h₁

example : h₁ ≠ 0 := by
  intro h
  have h' := congrArg homologyEquiv h
  rw [homologyEquiv_h₁, map_zero] at h'
  norm_num at h'

example (n : ℤ) : n • h₁ = 0 ↔ n = 0 := by
  rw [← homologyEquiv.map_eq_zero_iff, map_smul, homologyEquiv_h₁]
  simp only [smul_eq_mul, mul_one]

example : CoefficientHomologyZero.zeroEquiv ℤ L M
    (C.d 1 0 (HomologyOne.generator ℤ L 1 ⊗ₜ[ℤ] b)) = -(2 : ℤ) • a := by
  rw [coefficientComplex_d_succ, CoefficientHomologyZero.differential_action]
  apply ULift.ext
  ext <;> norm_num [a, b]

example : C.d 1 0 (HomologyOne.generator ℤ L 1 ⊗ₜ[ℤ] b) ≠ 0 := by
  intro h
  have h' := congrArg (fun p => (CoefficientHomologyZero.zeroEquiv ℤ L M p).down.1) h
  rw [coefficientComplex_d_succ, CoefficientHomologyZero.differential_action] at h'
  norm_num [b] at h'

example : CoefficientHomologyZero.classOf ℤ L M ((2 : ℤ) • a) = 0 := by
  have h := CoefficientHomologyZero.classOf_lie ℤ L M 1 b
  convert h using 1 <;> apply ULift.ext <;> ext <;> norm_num [a, b]

example : firstDetector (CoefficientHomologyZero.classOf ℤ L M a) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [firstReduction, a]

example : CoefficientHomologyZero.classOf ℤ L M a ≠ 0 := by
  intro h
  have h' := congrArg firstDetector h
  rw [CoefficientHomologyZero.desc_classOf, map_zero] at h'
  norm_num [firstReduction, a] at h'

example : CoefficientHomologyZero.classOf ℤ L M ((3 : ℤ) • b) = 0 := by
  have h := CoefficientHomologyZero.classOf_lie ℤ L M 1 c
  convert h using 1 <;> apply ULift.ext <;> ext <;> norm_num [b, c]

example : secondDetector (CoefficientHomologyZero.classOf ℤ L M b) = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [secondReduction, b]

example : actionEnd b ≠ 0 := by
  intro h
  have h' := congrArg (fun m : M => m.down.1) h
  norm_num [actionEnd, CoefficientHomologyOne.cyclicOperator, e, b] at h'

example (z : C.homology 1) :
    HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M actionEnd) 1 z = 0 := by
  apply (CoefficientHomologyOne.rankOneEquiv ℤ L M e).injective
  rw [CoefficientHomologyOne.rankOneEquiv_naturality, map_zero]
  apply Subtype.ext
  exact (CoefficientHomologyOne.rankOneEquiv ℤ L M e z).property 1

end IntegralFirstHomologyActionTests
