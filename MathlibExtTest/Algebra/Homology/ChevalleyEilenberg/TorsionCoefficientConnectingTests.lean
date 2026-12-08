/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingCriteria
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyRankOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroDesc
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A native connecting isomorphism with a torsion coefficient quotient

Multiplication by two and reduction modulo two give an actual short
exact coefficient sequence. The two lifted integral coefficients have
generator action multiplication by two; the quotient has trivial action.
Projectivity of the integral Lie algebra earns CE exactness without a
flat quotient hypothesis. Native connecting is an isomorphism even
though the middle H₀ is nonzero: its adjacent homology maps vanish.
There is no scalar-linear section of this coefficient quotient.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg

namespace TorsionCoefficientConnectingTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev A := ULift.{0} ℤ
private abbrev Q := TrivialLieModule ℤ L (ZMod 2)
private def qEquiv : Q ≃ₗ[ℤ] ZMod 2 := TrivialLieModule.equiv ℤ L (ZMod 2)
private def oneA : A := ULift.up 1
private def oneQ : Q := qEquiv.symm 1
private def e : ℤ ≃ₗ[ℤ] L := LinearEquiv.refl ℤ ℤ

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L A where
  bracket x a := ULift.up (2 * x * a.down)
  add_lie x y a := by apply ULift.ext; change 2 * (x + y) * a.down = _; ring
  lie_add x a b := by apply ULift.ext; change 2 * x * (a.down + b.down) = _; ring
  leibniz_lie x y a := by
    apply ULift.ext
    change 2 * x * (2 * y * a.down) = 2 * ⁅x, y⁆ * a.down + 2 * y * (2 * x * a.down)
    rw [bracket_zero]
    ring

local instance : LieModule ℤ L A where
  smul_lie r x a := by apply ULift.ext; change 2 * (r * x) * a.down = _; ring
  lie_smul r x a := by apply ULift.ext; change 2 * x * (r * a.down) = _; ring

private def inclusion : A →ₗ⁅ℤ,L⁆ A where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' x a := by apply ULift.ext; change 2 * (2 * x * a.down) = _; ring

private def reduction : A →ₗ[ℤ] ZMod 2 where
  toFun a := a.down
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Int.cast_mul, zsmul_eq_mul]

private theorem reduction_action (x : L) (a : A) : reduction ⁅x, a⁆ = 0 := by
  change ((2 * x * a.down : ℤ) : ZMod 2) = 0
  simp only [Int.cast_mul]
  norm_num

private def quotient : A →ₗ⁅ℤ,L⁆ Q where
  toLinearMap := qEquiv.symm.toLinearMap.comp reduction
  map_lie' x a := by
    rw [trivial_lie_zero]
    change qEquiv.symm (reduction ⁅x, a⁆) = 0
    rw [reduction_action, map_zero]

private theorem zero : quotient.comp inclusion = 0 := by
  ext a
  apply qEquiv.injective
  change (((2 * a.down : ℤ) : ZMod 2)) = 0
  simp only [Int.cast_mul]
  norm_num

private theorem inclusion_injective : Function.Injective inclusion := by
  intro a b h
  apply ULift.ext
  have h' := congrArg ULift.down h
  change 2 * a.down = 2 * b.down at h'
  omega

private theorem coefficient_exact : Function.Exact inclusion quotient := by
  intro a
  constructor
  · intro ha
    have hcast := congrArg qEquiv ha
    change (a.down : ZMod 2) = 0 at hcast
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.down 2).mp hcast
    refine ⟨ULift.up b, ?_⟩
    apply ULift.ext
    exact hb.symm
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact congrArg (fun f => f b) zero

private theorem quotient_surjective : Function.Surjective quotient := by
  intro q
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (qEquiv q)
  refine ⟨ULift.up a, ?_⟩
  apply qEquiv.injective
  change (a : ZMod 2) = qEquiv q
  exact ha

private def exactSequence :
    (CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).ShortExact :=
  CoefficientSequence.sourceShortExact ℤ L inclusion quotient zero
    inclusion_injective coefficient_exact quotient_surjective

private def tensorHypothesis : (∀ n, Module.Flat ℤ (⋀[ℤ]^n L)) ∨ Module.Flat ℤ Q ∨
    Nonempty ((CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting) :=
  Or.inl (CoefficientSequence.exterior_terms_flat_of_projective ℤ L)

private abbrev CA := coefficientComplex ℤ L A
private abbrev CQ := coefficientComplex ℤ L Q
private def δ := CoefficientSequence.connecting ℤ L inclusion quotient zero
  exactSequence tensorHypothesis 0
private def generatorClass : CQ.homology 1 :=
  CoefficientHomologyOne.classOf ℤ L Q 1 oneQ (trivial_lie_zero _ _)
private def firstClass : CA.homology 0 := CoefficientHomologyZero.classOf ℤ L A oneA
private def detector : CA.homology 0 →ₗ[ℤ] ZMod 2 :=
  CoefficientHomologyZero.desc ℤ L A (ZMod 2) reduction reduction_action

private theorem invariant_zero (a : LieModule.maxTrivSubmodule ℤ L A) : a.val = 0 := by
  have h := congrArg ULift.down (a.property 1)
  change 2 * a.val.down = 0 at h
  apply ULift.ext
  omega

local instance : Subsingleton (CA.homology 1) where
  allEq x y := by
    apply (CoefficientHomologyOne.rankOneEquiv ℤ L A e).injective
    apply Subtype.ext
    rw [invariant_zero, invariant_zero]

private theorem preceding_map_zero :
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L A quotient) 1).hom = 0 := by
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, map_zero]

private theorem following_map_zero :
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L A inclusion) 0).hom = 0 := by
  ext z
  obtain ⟨a, rfl⟩ := CoefficientHomologyZero.classMap_surjective ℤ L A z
  rw [CoefficientHomologyZero.classOf_naturality]
  have ha : inclusion a = ⁅(1 : L), a⁆ := by
    apply ULift.ext
    change 2 * a.down = 2 * 1 * a.down
    ring
  rw [ha, CoefficientHomologyZero.classOf_lie]

private def connectingIso : CQ.homology 1 ≅ CA.homology 0 :=
  CoefficientSequence.connectingIso ℤ L inclusion quotient zero exactSequence tensorHypothesis 0
    preceding_map_zero following_map_zero

private theorem connecting_generator : δ generatorClass = -firstClass := by
  have ha : inclusion oneA = ⁅(1 : L), oneA⁆ := by
    apply ULift.ext
    norm_num [inclusion, oneA]
  have h := CoefficientSequence.connecting_classOf_preimage ℤ L inclusion quotient zero
    exactSequence tensorHypothesis 1 oneA oneA ha
  have hq : quotient oneA = oneQ := by
    apply qEquiv.injective
    norm_num [quotient, reduction, oneA, oneQ]
  simpa only [hq] using h

private theorem detector_firstClass : detector firstClass = 1 := by
  rw [CoefficientHomologyZero.desc_classOf]
  norm_num [reduction, oneA]

example : ⁅(1 : L), oneA⁆ ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  norm_num [oneA] at h'

example : oneQ ≠ 0 := by
  intro h
  have h' := congrArg qEquiv h
  norm_num [oneQ] at h'

example : (2 : ℤ) • oneQ = 0 := by
  apply qEquiv.injective
  norm_num [oneQ, zsmul_eq_mul]

example : δ generatorClass = -firstClass := connecting_generator

example : detector (δ generatorClass) = 1 := by
  rw [connecting_generator, map_neg, detector_firstClass]
  norm_num

example : δ generatorClass ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [connecting_generator, map_neg, detector_firstClass, map_zero] at h'
  norm_num at h'

example : firstClass ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [detector_firstClass, map_zero] at h'
  norm_num at h'

example : IsIso δ :=
  (CoefficientSequence.connecting_isIso_iff ℤ L inclusion quotient zero exactSequence
    tensorHypothesis 0).mpr ⟨preceding_map_zero, following_map_zero⟩

example : connectingIso.hom generatorClass ≠ 0 := by
  change δ generatorClass ≠ 0
  intro h
  have h' := congrArg detector h
  rw [connecting_generator, map_neg, detector_firstClass, map_zero] at h'
  norm_num at h'

example : ¬∃ s : Q →ₗ[ℤ] A, quotient.toLinearMap.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have ht : (2 : ℤ) • oneQ = 0 := by
    apply qEquiv.injective
    norm_num [oneQ, zsmul_eq_mul]
  have h := congrArg s ht
  rw [map_smul, map_zero] at h
  have hd := congrArg ULift.down h
  change 2 * (s oneQ).down = 0 at hd
  have hs0 : s oneQ = 0 := by apply ULift.ext; omega
  have hg := LinearMap.congr_fun hs oneQ
  rw [hs0, map_zero] at hg
  have hq := congrArg qEquiv hg
  norm_num [oneQ] at hq

end TorsionCoefficientConnectingTests
