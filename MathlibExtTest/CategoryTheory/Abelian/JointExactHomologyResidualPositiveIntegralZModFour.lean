/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualDetection
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import MathlibExtTest.CategoryTheory.Abelian.MappedCoefficientPositiveKernelCokernelZModFour
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Genuine positive integral residual classes and noninvertible original maps

The two actual identity exact functors have zero left kernel, so the right
residual quotient retains the published nonzero integral homology class in
every degree `n+1`. The two target coordinate pairs have opposite nonzero
obstructions, while their diagonal sum has a shared original source. Integer
two kills the residual class and proves nonflatness; integer three preserves
it. The original nonzero twice complex map kills that class under the actual
residual functor and its canonical End-ring reader. The earned native residual
exact sequence has a genuinely nonzero final obstruction arrow.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.CoefficientObstructionIntegralZModFour
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour
open MathlibExtTest.MappedCoefficientPositiveKernelCokernelZModFour

namespace MathlibExtTest.JointExactHomologyResidualPositiveIntegralZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual identity comparison earns original left target-cycle lifts.**
For `R=ZMod 4`, original `leftRetract,originalIntegralComplex`, and every `n+1`,
native identity homology surjectivity gives the original cycle-lifting condition.

Source: actual identity exact homology law and the earned original cycle-lifting criterion.
-/
theorem identityCycleLifts (n : ℕ) :
    ∀ z : coefficientCycles (leftRetract.map (𝟭 (ModuleCat.{0} R)))
        (originalIntegralComplex.map (exactCoefficientFunctor (𝟭 (ModuleCat.{0} R)))) (n + 1),
      ∃ x : coefficientCycles leftRetract originalIntegralComplex (n + 1),
        z - exactCoefficientCycleLinearMap (𝟭 (ModuleCat.{0} R))
            leftRetract originalIntegralComplex (n + 1) x ∈
          coefficientBoundaries (leftRetract.map (𝟭 (ModuleCat.{0} R)))
            (originalIntegralComplex.map (exactCoefficientFunctor (𝟭 (ModuleCat.{0} R))))
              (n + 1) := by
  apply (exactCoefficientHomologyLinearMap_surjective_iff (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)).mp
  intro h
  exact ⟨h, exactCoefficientHomologyLinearMap_id leftRetract originalIntegralComplex (n + 1) h⟩

/-- **The actual identity/identity restricted right image is zero.**
For every `n`, an original left-kernel vector is zero by the native identity
comparison law, so its actual right image is zero in the original integral homology module.

Source: actual native identity exact homology law and original restricted-image witnesses.
-/
theorem identityRightKernelImage_eq_bot (n : ℕ) :
    jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) = ⊥ := by
  apply Submodule.ext
  intro y
  change y ∈ jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R))
    (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1) ↔ y = 0
  constructor
  · rintro ⟨h, hh⟩
    have hz : h.val = 0 :=
      (exactCoefficientHomologyLinearMap_id leftRetract originalIntegralComplex (n + 1)
        h.val).symm.trans h.property
    change exactCoefficientHomologyLinearMap (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) h.val = y at hh
    rw [exactCoefficientHomologyLinearMap_id] at hh
    exact hh.symm.trans hz
  · rintro rfl
    exact ⟨0, map_zero (jointExactHomologyRightKernelMap (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1))⟩

/-- **The actual right residual quotient retains the original positive integral class.**
For every `n`, native quotient projection sends the published nonzero
`positiveHomologyClass n` to the quotient by the actual identity left-kernel image.

Source: actual original positive integral homology vector and earned right residual quotient.
-/
def positiveResidualClass (n : ℕ) :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ⧸
      jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract originalIntegralComplex (n + 1) :=
  Submodule.Quotient.mk (positiveHomologyClass n)

/-- **The actual positive integral residual class is nonzero.**
For every `n`, the actual restricted image is zero, so residual class zero would
kill the published original nonzero integral homology vector.

Source: actual identity restricted-image computation and native quotient zero criterion.
-/
theorem positiveResidualClass_ne_zero (n : ℕ) : positiveResidualClass n ≠ 0 := by
  intro he
  have hm := Submodule.Quotient.mk_eq_zero.mp he
  rw [identityRightKernelImage_eq_bot] at hm
  exact positiveHomologyClass_ne_zero n hm

/-- **The actual zero-left/positive-right target pair has the nonzero
positive residual obstruction.**
For every `n`, the original source zero is an actual left lift, so the earned
obstruction of `(0,positiveHomologyClass n)` is `positiveResidualClass n`.

Source: earned actual right-coordinate residual formula and original positive integral vector.
-/
theorem positiveRightPair_obstruction (n : ℕ) :
    jointExactHomologyLiftObstruction (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)
        (0, positiveHomologyClass n) = positiveResidualClass n :=
  jointExactHomologyLiftObstruction_right (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n) (positiveHomologyClass n)

/-- **The actual positive-left/zero-right target pair has the opposite residual class.**
For every `n`, the original positive homology vector is its actual identity
left lift; the earned right difference is the negative original positive class.

Source: actual identity left lift and the earned residual arbitrary-lift formula.
-/
theorem positiveLeftPair_obstruction (n : ℕ) :
    jointExactHomologyLiftObstruction (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)
        (positiveHomologyClass n, 0) = -positiveResidualClass n := by
  rw [jointExactHomologyLiftObstruction_of_lift (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)
    (positiveHomologyClass n, 0) (positiveHomologyClass n)
    (exactCoefficientHomologyLinearMap_id leftRetract originalIntegralComplex (n + 1)
      (positiveHomologyClass n))]
  rw [exactCoefficientHomologyLinearMap_id, zero_sub]
  exact map_neg _ _

/-- **The actual two positive coordinate pairs have a shared-source diagonal sum.**
For every `n`, their sum has the original positive homology vector as one source
under both actual identity comparisons, so its earned residual obstruction is zero.

Source: actual native identity homology coordinates and the earned common-source zero criterion.
-/
theorem positiveDiagonalPair_obstruction_zero (n : ℕ) :
    jointExactHomologyLiftObstruction (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)
        ((positiveHomologyClass n, 0) + (0, positiveHomologyClass n)) = 0 := by
  apply (jointExactHomologyLiftObstruction_zero_iff (𝟭 (ModuleCat.{0} R))
    (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n) _).mpr
  refine ⟨positiveHomologyClass n, ?_, ?_⟩
  · change exactCoefficientHomologyLinearMap (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveHomologyClass n) =
        positiveHomologyClass n + 0
    rw [exactCoefficientHomologyLinearMap_id, add_zero]
  · change exactCoefficientHomologyLinearMap (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveHomologyClass n) =
        0 + positiveHomologyClass n
    rw [exactCoefficientHomologyLinearMap_id, zero_add]

/-- **Integer two kills the actual nonzero positive residual class.**
For every `n`, native residual quotient projection preserves the original
integer-two action which kills the published positive homology vector.

Source: actual positive integral scalar witness and native linear quotient projection.
-/
theorem positiveResidualClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positiveResidualClass n = 0 := by
  change (2 : ℤ) •
    (jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)).mkQ (positiveHomologyClass n) = 0
  rw [← map_smul, positiveHomologyClass_two_smul_zero, map_zero]

/-- **Integer three preserves the actual nonzero positive residual class.**
For every `n`, the original residual class satisfies `2q=0`, so the actual
integer action `3q=(2+1)q` returns the same nonzero class.

Source: earned positive residual integer-two witness and native scalar addition.
-/
theorem positiveResidualClass_three_smul (n : ℕ) :
    (3 : ℤ) • positiveResidualClass n = positiveResidualClass n := by
  rw [show (3 : ℤ) = 2 + 1 by decide, add_smul,
    positiveResidualClass_two_smul_zero, one_smul, zero_add]

/-- **The actual restricted right identity map cannot supply the positive correction.**
For every `n`, its actual restricted image is zero, so it cannot lift the
published nonzero original positive homology vector through the left kernel.

Source: actual restricted-image computation and original positive homology nonzero.
-/
theorem identityRightKernelMap_not_surjective (n : ℕ) :
    ¬ Function.Surjective (jointExactHomologyRightKernelMap (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1)) := by
  intro hs
  obtain ⟨h, hh⟩ := hs (positiveHomologyClass n)
  have hm : positiveHomologyClass n ∈
      jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract originalIntegralComplex (n + 1) := ⟨h, hh⟩
  rw [identityRightKernelImage_eq_bot] at hm
  exact positiveHomologyClass_ne_zero n hm

/-- **The actual original nonzero twice complex map kills the positive residual class.**
For every `n`, native identity comparison naturality identifies its actual
right target map with the original zero homology map of `twiceComplexMap`.

Source: published original twice-map homology zero and earned residual quotient naturality.
-/
theorem twiceResidualMap_positive_zero (n : ℕ) :
    jointExactHomologyResidualMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract twiceComplexMap (n + 1) (positiveResidualClass n) = 0 := by
  have hz : ((coefficientHomologyFunctor leftRetract (n + 1)).map twiceComplexMap).hom
      (positiveHomologyClass n) = 0 :=
    congrArg (fun f : (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ⟶
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex =>
        f.hom (positiveHomologyClass n)) (twiceHomologyMap_zero n)
  have hn := exactCoefficientHomologyLinearMap_naturality (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) twiceComplexMap (positiveHomologyClass n)
  rw [exactCoefficientHomologyLinearMap_id, exactCoefficientHomologyLinearMap_id] at hn
  have ht := hn.symm.trans hz
  change (jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)).mkQ
      (((coefficientHomologyFunctor leftRetract (n + 1)).map
        ((exactCoefficientFunctor (𝟭 (ModuleCat.{0} R))).mapShortComplex.map twiceComplexMap)).hom
          (positiveHomologyClass n)) = 0
  rw [ht, map_zero]

/-- **The original nonzero map kills a genuinely nonzero actual residual class.**
For every `n`, `twiceComplexMap` is a nonzero original complex morphism, while
its residual image of the actual nonzero positive class is zero.

Source: published original twice-map nonzero and earned positive residual-class computation.
-/
theorem original_nonzero_map_kills_nonzero_residual (n : ℕ) :
    twiceComplexMap ≠ 0 ∧ positiveResidualClass n ≠ 0 ∧
      jointExactHomologyResidualMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract twiceComplexMap (n + 1) (positiveResidualClass n) = 0 :=
  ⟨twiceComplexMap_nonzero, positiveResidualClass_ne_zero n, twiceResidualMap_positive_zero n⟩

/-- **The canonical original End-ring reader retains the actual positive residual annihilation.**
For every `n`, the actual residual functor uses public `mapEndRingHom` on
`End.of twiceComplexMap`; its native module value kills the original nonzero
positive residual class.

Source: canonical public FunctorEnd and the earned original residual quotient map computation.
-/
theorem canonicalTwiceEnd_positive_zero (n : ℕ) :
    ((jointExactHomologyResidualFunctor (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract (n + 1)).mapEndRingHom originalIntegralComplex (End.of twiceComplexMap)).asHom.hom
        (positiveResidualClass n) = 0 := by
  exact twiceResidualMap_positive_zero n

/-- **The earned native residual sequence has the original positive nonzero final-arrow value.**
For every `n`, its final arrow sends the actual zero-left/positive-right pair
to the native lift of the original nonzero positive residual class.

Source: actual residual sequence ULift coordinates and earned right-coordinate obstruction.
-/
theorem residualSequence_positive_value (n : ℕ) :
    (jointExactHomologyResidualSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)).g
        (ULift.up (0, positiveHomologyClass n)) = ULift.up (positiveResidualClass n) := by
  rw [jointExactHomologyResidualSequence_g_apply, positiveRightPair_obstruction]

/-- **The actual native residual sequence has a genuinely nonzero final obstruction arrow.**
For every `n`, its original zero-left/positive-right pair has a nonzero residual
value, so the native final epimorphism cannot be the zero morphism.

Source: actual native residual sequence value and earned positive residual-class nonzero.
-/
theorem residualSequence_final_nonzero (n : ℕ) :
    (jointExactHomologyResidualSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)).g ≠ 0 := by
  intro he
  let S := jointExactHomologyResidualSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (identityCycleLifts n)
  have hv := congrArg (fun f : S.X₂ ⟶ S.X₃ =>
    f (ULift.up (0, positiveHomologyClass n))) he
  rw [residualSequence_positive_value] at hv
  exact positiveResidualClass_ne_zero n (congrArg ULift.down hv)

/-- **The actual integral residual quotient is genuinely nonflat.**
For every `n`, its original nonzero positive residual class is killed by the
regular integer scalar two, contradicting native regular-scalar injectivity for flat modules.

Source: actual positive residual nonzero/scalar witnesses and native flat-module scalar theorem.
-/
theorem positiveResidualModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ
      ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ⧸
        jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
          leftRetract originalIntegralComplex (n + 1)) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ⧸
      jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract originalIntegralComplex (n + 1)) hr
  change Function.Injective (fun q :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ⧸
      jointExactHomologyRightKernelImage (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract originalIntegralComplex (n + 1) => (2 : ℤ) • q) at hi
  exact positiveResidualClass_ne_zero n
    (hi ((positiveResidualClass_two_smul_zero n).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.JointExactHomologyResidualPositiveIntegralZModFour
