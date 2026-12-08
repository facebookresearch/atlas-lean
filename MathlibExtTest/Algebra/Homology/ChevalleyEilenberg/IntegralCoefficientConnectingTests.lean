/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CyclicCoefficientTransgression
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingCriteria
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroTrivial
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero integral CE coefficient connecting map

The integral Lie generator acts on lifted pairs by `(a,b) ↦ (5b,0)`.
The first-coordinate inclusion and second-coordinate quotient form an
actual short exact coefficient sequence with trivial outer actions.
It has distinct scalar-linear sections and no Lie-equivariant section.
The actual native connecting map sends the invariant generator class
to minus five times the first coefficient class. The middle H₀ retains
a nonzero order-five quotient class, so connecting is not surjective.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg

namespace IntegralCoefficientConnectingTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev T := TrivialLieModule ℤ L ℤ
private abbrev N := ULift.{0} (ℤ × ℤ)
private def tEquiv : T ≃ₗ[ℤ] ℤ := TrivialLieModule.equiv ℤ L ℤ
private def oneT : T := tEquiv.symm 1
private def e : ℤ ≃ₗ[ℤ] L := LinearEquiv.refl ℤ ℤ

private theorem bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : LieRingModule L N where
  bracket x n := ULift.up (5 * x * n.down.2, 0)
  add_lie x y n := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_add x n m := by apply ULift.ext; ext <;> dsimp <;> ring
  leibniz_lie x y n := by apply ULift.ext; ext <;> simp [bracket_zero]

local instance : LieModule ℤ L N where
  smul_lie r x n := by apply ULift.ext; ext <;> dsimp <;> ring
  lie_smul r x n := by apply ULift.ext; ext <;> dsimp <;> ring

local instance : Module.Flat ℤ T := Module.Flat.of_linearEquiv tEquiv

private def inclusion : T →ₗ⁅ℤ,L⁆ N where
  toLinearMap :=
    { toFun a := ULift.up (tEquiv a, 0)
      map_add' a b := by apply ULift.ext; ext <;> simp only [map_add]
      map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_zero] }
  map_lie' x a := by
    rw [trivial_lie_zero, map_zero]
    apply ULift.ext
    ext <;> simp

private def quotient : N →ₗ⁅ℤ,L⁆ T where
  toLinearMap :=
    { toFun n := tEquiv.symm n.down.2
      map_add' n m := tEquiv.symm.map_add _ _
      map_smul' r n := tEquiv.symm.map_smul _ _ }
  map_lie' x n := by
    rw [trivial_lie_zero]
    change tEquiv.symm 0 = 0
    exact map_zero _

private theorem zero : quotient.comp inclusion = 0 := by
  ext a
  change tEquiv.symm 0 = 0
  exact map_zero _

private theorem inclusion_injective : Function.Injective inclusion := by
  intro a b h
  apply tEquiv.injective
  exact congrArg (fun n : N => n.down.1) h

private theorem coefficient_exact : Function.Exact inclusion quotient := by
  intro n
  constructor
  · intro hn
    have h₂ : n.down.2 = 0 := by
      have h := congrArg tEquiv hn
      change tEquiv (tEquiv.symm n.down.2) = tEquiv 0 at h
      rw [LinearEquiv.apply_symm_apply, map_zero] at h
      exact h
    refine ⟨tEquiv.symm n.down.1, ?_⟩
    apply ULift.ext
    ext <;> simp [inclusion, h₂]
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact congrArg (fun f => f a) zero

private theorem quotient_surjective : Function.Surjective quotient := by
  intro q
  refine ⟨ULift.up (0, tEquiv q), ?_⟩
  exact tEquiv.symm_apply_apply q

private def exactSequence :
    (CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).ShortExact :=
  CoefficientSequence.sourceShortExact ℤ L inclusion quotient zero
    inclusion_injective coefficient_exact quotient_surjective

private def tensorHypothesis : (∀ n, Module.Flat ℤ (⋀[ℤ]^n L)) ∨ Module.Flat ℤ T ∨
    Nonempty ((CoefficientSequence.sourceShortComplex ℤ L inclusion quotient zero).Splitting) :=
  Or.inr (Or.inl inferInstance)

private def section : T →ₗ[ℤ] N where
  toFun q := ULift.up (0, tEquiv q)
  map_add' a b := by apply ULift.ext; ext <;> simp only [map_add]
  map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_zero]

private def otherSection : T →ₗ[ℤ] N where
  toFun q := ULift.up (7 * tEquiv q, tEquiv q)
  map_add' a b := by apply ULift.ext; ext <;> simp only [map_add] <;> ring
  map_smul' r a := by apply ULift.ext; ext <;> simp only [map_smul, smul_eq_mul] <;> ring

private theorem section_spec : quotient.toLinearMap.comp section = LinearMap.id := by
  ext q
  exact tEquiv.symm_apply_apply q

private theorem otherSection_spec : quotient.toLinearMap.comp otherSection = LinearMap.id := by
  ext q
  exact tEquiv.symm_apply_apply q

private def invariantOne : LieModule.maxTrivSubmodule ℤ L T :=
  ⟨oneT, fun x => trivial_lie_zero x oneT⟩

private def generatorClass : (coefficientComplex ℤ L T).homology 1 :=
  CoefficientHomologyOne.classOf ℤ L T 1 oneT (trivial_lie_zero _ _)

private def δ := CoefficientSequence.connecting ℤ L inclusion quotient zero
  exactSequence tensorHypothesis 0

private def readFirst : (coefficientComplex ℤ L T).homology 0 →ₗ[ℤ] ℤ :=
  tEquiv.toLinearMap.comp (CoefficientHomologyZero.trivialActionEquiv ℤ L T).toLinearMap

private theorem readFirst_class (a : T) :
    readFirst (CoefficientHomologyZero.classOf ℤ L T a) = tEquiv a := by
  rw [readFirst, LinearMap.comp_apply, CoefficientHomologyZero.trivialActionEquiv_classOf]

private theorem action_preimage : inclusion ((5 : ℤ) • oneT) = ⁅(1 : L), section oneT⁆ := by
  apply ULift.ext
  ext <;> norm_num [inclusion, section, oneT, tEquiv, smul_eq_mul]

private theorem connecting_generator :
    δ generatorClass = -CoefficientHomologyZero.classOf ℤ L T ((5 : ℤ) • oneT) := by
  have h := CoefficientSequence.connecting_classOf_preimage ℤ L inclusion quotient zero
    exactSequence tensorHypothesis 1 (section oneT) ((5 : ℤ) • oneT) action_preimage
  have hs := LinearMap.congr_fun section_spec oneT
  change quotient (section oneT) = oneT at hs
  simpa only [hs] using h

private theorem readFirst_connecting : readFirst (δ generatorClass) = -5 := by
  rw [connecting_generator, map_neg, readFirst_class, map_smul]
  norm_num [oneT, tEquiv, smul_eq_mul]

private def reduction : N →ₗ[ℤ] ZMod 5 where
  toFun n := n.down.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Int.cast_mul, zsmul_eq_mul]

private theorem reduction_action (x : L) (n : N) : reduction ⁅x, n⁆ = 0 := by
  change ((5 * x * n.down.2 : ℤ) : ZMod 5) = 0
  simp only [Int.cast_mul]
  norm_num

private def readMiddle : (coefficientComplex ℤ L N).homology 0 →ₗ[ℤ] ZMod 5 :=
  CoefficientHomologyZero.desc ℤ L N (ZMod 5) reduction reduction_action

private theorem middle_image_nonzero :
    readMiddle (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L T inclusion) 0
      (CoefficientHomologyZero.classOf ℤ L T oneT)) = 1 := by
  rw [CoefficientHomologyZero.classOf_naturality, CoefficientHomologyZero.desc_classOf]
  norm_num [reduction, inclusion, oneT, tEquiv]

example : ⁅(1 : L), section oneT⁆ ≠ 0 := by
  intro h
  have h₁ := congrArg (fun n : N => n.down.1) h
  norm_num [section, oneT, tEquiv] at h₁

example : section oneT ≠ otherSection oneT := by
  intro h
  have h₁ := congrArg (fun n : N => n.down.1) h
  norm_num [section, otherSection, oneT, tEquiv] at h₁

example : readFirst (δ generatorClass) = -5 := readFirst_connecting

example : δ generatorClass ≠ 0 := by
  intro h
  have h' := congrArg readFirst h
  rw [readFirst_connecting, map_zero] at h'
  norm_num at h'

example : readMiddle
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L T inclusion) 0
      (CoefficientHomologyZero.classOf ℤ L T oneT)) = 1 := middle_image_nonzero

example : ¬Function.Surjective δ := by
  intro h
  have hzero := (CoefficientSequence.connecting_surjective_iff ℤ L inclusion quotient zero
    exactSequence tensorHypothesis 0).mp h
  have h' := congrArg (fun f => readMiddle (f (CoefficientHomologyZero.classOf ℤ L T oneT))) hzero
  rw [middle_image_nonzero, map_zero] at h'
  norm_num at h'

example : HomologicalComplex.homologyMap (coefficientComplexMap ℤ L T inclusion) 0
    (CoefficientHomologyZero.classOf ℤ L T ((5 : ℤ) • oneT)) = 0 := by
  have h := congrArg (fun f => f generatorClass)
    (CoefficientSequence.connecting_comp ℤ L inclusion quotient zero exactSequence tensorHypothesis 0)
  rw [connecting_generator, map_neg] at h
  exact neg_eq_zero.mp h

example : ¬∃ t : T →ₗ⁅ℤ,L⁆ N, quotient.comp t = LieModuleHom.id := by
  rintro ⟨t, ht⟩
  have hq := congrArg (fun f => tEquiv (f oneT)) ht
  change (t oneT).down.2 = tEquiv oneT at hq
  have hl := congrArg (fun n : N => n.down.1) (t.map_lie 1 oneT)
  rw [trivial_lie_zero, map_zero] at hl
  change 0 = 5 * (t oneT).down.2 at hl
  rw [hq] at hl
  norm_num [oneT, tEquiv] at hl

example : CoefficientSequence.sectionTransgression ℤ L inclusion quotient zero exactSequence e
    section section_spec =
      CoefficientSequence.sectionTransgression ℤ L inclusion quotient zero exactSequence e
        otherSection otherSection_spec :=
  CoefficientSequence.sectionTransgression_independent ℤ L inclusion quotient zero exactSequence e
    section section_spec otherSection otherSection_spec

end IntegralCoefficientConnectingTests
