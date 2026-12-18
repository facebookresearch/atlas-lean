/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologySecondaryTransportCriteria
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyPrimaryFiberTransitions
public import
  MathlibExtTest.CategoryTheory.Abelian.JointExactHomologyResidualPositiveIntegralZModFour

/-!
# Genuine integral primary-zero and secondary-nonzero joint classes

The actual right positive residual class includes as a nonzero joint class
with zero primary projection. Its primary-kernel chart has the same nonzero
secondary class, without invoking any global left-surjective hypothesis. The
actual two-stage native sequence has a nonzero first arrow and zero primary
arrow. The original nonzero twice complex map kills the positive primary-kernel
class; its transport kernel has a nonzero class killed by integer two, proving
genuine nonflatness of that actual kernel module.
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
open MathlibExtTest.JointExactHomologyResidualPositiveIntegralZModFour

namespace MathlibExtTest.JointExactHomologyTwoStagePositiveIntegralZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual right positive residual class gives its original joint cokernel class.**
For `R=ZMod 4`, original `leftRetract,originalIntegralComplex`, and every `n+1`,
the actual residual inclusion retains the published nonzero integral homology class.

Source: earned actual residual inclusion and the existing positive integral residual class.
-/
def positiveJointClass (n : ℕ) :
    ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) ⧸
        (jointExactHomologyLinearMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
          leftRetract originalIntegralComplex (n + 1)).range :=
  jointExactHomologyResidualInclusion (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (positiveResidualClass n)

/-- **The actual positive joint class retains the zero-left/positive-right pair.**
For every `n`, its original joint representative is `(0,positiveHomologyClass n)`.

Source: actual residual inclusion representatives and the original positive integral vector.
-/
theorem positiveJointClass_value (n : ℕ) :
    positiveJointClass n = Submodule.Quotient.mk (0, positiveHomologyClass n) := rfl

/-- **The actual positive joint class has zero primary projection.**
For every `n`, its actual left coordinate is zero; the earned residual
inclusion lies in the primary kernel without a global left lifting premise.

Source: actual primary zero on the earned original residual inclusion.
-/
theorem positiveJointClass_primary_zero (n : ℕ) :
    jointExactHomologyPrimaryProjection (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveJointClass n) = 0 :=
  jointExactHomologyPrimaryProjection_inclusion (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (positiveResidualClass n)

/-- **The actual positive joint class is nonzero despite its zero primary projection.**
For every `n`, the earned injective residual inclusion retains the original
nonzero positive residual class, so primary zero alone does not give a shared source lift.

Source: actual residual inclusion zero criterion and existing positive residual nonzero.
-/
theorem positiveJointClass_ne_zero (n : ℕ) : positiveJointClass n ≠ 0 := by
  intro hz
  exact positiveResidualClass_ne_zero n
    ((jointExactHomologyResidualInclusion_zero_iff (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1) _).mp hz)

/-- **The earned secondary kernel chart retains the original positive primary-kernel class.**
For every `n`, the native primary-kernel vector is the chart of the actual
positive residual class, with its proved primary-zero joint value retained.

Source: earned actual secondary kernel chart and existing positive integral residual class.
-/
def positivePrimaryKernelClass (n : ℕ) :
    (jointExactHomologyPrimaryProjection (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)).ker :=
  jointExactHomologySecondaryKernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (positiveResidualClass n)

/-- **The actual positive primary-kernel class has the original positive joint value.**
For every `n`, its underlying vector is the actual nonzero `positiveJointClass n`.

Source: earned secondary kernel chart's actual residual-inclusion value.
-/
theorem positivePrimaryKernelClass_value (n : ℕ) :
    (positivePrimaryKernelClass n).val = positiveJointClass n := rfl

/-- **The actual positive primary-kernel vector is nonzero.**
For every `n`, its original underlying joint class is the actual nonzero
positive residual inclusion class.

Source: actual positive joint value and native subtype zero equality.
-/
theorem positivePrimaryKernelClass_ne_zero (n : ℕ) : positivePrimaryKernelClass n ≠ 0 := by
  intro hz
  exact positiveJointClass_ne_zero n (congrArg Subtype.val hz)

/-- **The actual secondary class of the positive primary-kernel vector is the
positive residual class.**
For every `n`, the earned native inverse chart retains the original positive
residual vector, with no global left-surjectivity data supplied.

Source: actual secondary kernel chart and its native original inverse equation.
-/
theorem positivePrimaryKernelClass_secondary (n : ℕ) :
    jointExactHomologySecondaryClass (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positivePrimaryKernelClass n) =
        positiveResidualClass n :=
  (jointExactHomologySecondaryKernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)).symm_apply_apply (positiveResidualClass n)

/-- **The actual positive class has nonzero secondary obstruction after zero primary obstruction.**
For every `n`, its computed secondary value is the original nonzero positive
residual class, so the two stages distinguish this genuine failed shared-source lift.

Source: earned positive secondary value and existing positive residual nonzero.
-/
theorem positivePrimaryKernelClass_secondary_nonzero (n : ℕ) :
    jointExactHomologySecondaryClass (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positivePrimaryKernelClass n) ≠ 0 := by
  rw [positivePrimaryKernelClass_secondary]
  exact positiveResidualClass_ne_zero n

/-- **The actual primary-fiber transition from zero to the positive joint class
is positive residual.**
For every `n`, the positive joint class and zero have the same actual primary
projection; their earned transition retains the original nonzero positive residual class.

Source: actual positive primary zero and the earned residual transition inclusion formula.
-/
theorem positivePrimaryFiberTransition_value (n : ℕ) :
    jointExactHomologyPrimaryFiberTransition (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveJointClass n) 0
      (by rw [positiveJointClass_primary_zero, map_zero]) =
        positiveResidualClass n := by
  apply jointExactHomologyResidualInclusion_injective (𝟭 (ModuleCat.{0} R))
    (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1)
  rw [jointExactHomologyPrimaryFiberTransition_inclusion, sub_zero] <;> rfl

/-- **The original nonzero twice map kills the actual positive primary-kernel vector.**
For every `n`, the earned kernel-chart naturality transports the existing
actual residual annihilation by `twiceComplexMap` to the original primary-kernel map.

Source: actual secondary chart naturality and existing positive residual twice-map computation.
-/
theorem twicePrimaryKernelMap_positive_zero (n : ℕ) :
    jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract twiceComplexMap (n + 1) (positivePrimaryKernelClass n) = 0 := by
  change jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract twiceComplexMap (n + 1)
      (jointExactHomologySecondaryKernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract originalIntegralComplex (n + 1) (positiveResidualClass n)) = 0
  rw [jointExactHomologySecondaryKernelEquiv_naturality, twiceResidualMap_positive_zero, map_zero]

/-- **The actual twice-transport kernel contains the original nonzero positive
primary-kernel class.**
For every `n`, the native kernel vector retains its computed original
positive source class and the earned zero image under the nonzero original twice complex map.

Source: actual positive primary-kernel annihilation and native map-kernel subtype.
-/
def positiveTransportKernelClass (n : ℕ) :
    (jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract twiceComplexMap (n + 1)).ker :=
  ⟨positivePrimaryKernelClass n, twicePrimaryKernelMap_positive_zero n⟩

/-- **The actual positive twice-transport kernel class is nonzero.**
For every `n`, its original native primary-kernel value is the proved nonzero
positive class, so the actual transport kernel is nontrivial.

Source: actual positive primary-kernel nonzero and native subtype value equality.
-/
theorem positiveTransportKernelClass_ne_zero (n : ℕ) : positiveTransportKernelClass n ≠ 0 := by
  intro hz
  exact positivePrimaryKernelClass_ne_zero n (congrArg Subtype.val hz)

/-- **The actual transport-kernel chart reads the original positive residual-kernel value.**
For every `n`, the actual kernel equivalence sends the positive transport
class to the original positive residual class in the kernel of the twice residual quotient map.

Source: earned transport-kernel equivalence value and actual positive secondary computation.
-/
theorem positiveTransportKernelClass_residual_value (n : ℕ) :
    (jointExactHomologySecondaryTransportKernelEquiv (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract twiceComplexMap (n + 1)
        (positiveTransportKernelClass n)).val = positiveResidualClass n := by
  rw [jointExactHomologySecondaryTransportKernelEquiv_val]
  exact positivePrimaryKernelClass_secondary n

/-- **Integer two kills the actual nonzero positive primary-kernel class.**
For every `n`, the earned linear kernel chart transports the existing
integer-two zero action on the original positive residual class.

Source: actual secondary kernel-chart linearity and positive residual integer-two witness.
-/
theorem positivePrimaryKernelClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positivePrimaryKernelClass n = 0 := by
  change (2 : ℤ) • jointExactHomologySecondaryKernelEquiv (𝟭 (ModuleCat.{0} R))
    (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1) (positiveResidualClass n) = 0
  rw [← map_smul, positiveResidualClass_two_smul_zero, map_zero]

/-- **Integer two kills the actual nonzero positive twice-transport kernel class.**
For every `n`, native kernel inclusion retains the original integer action,
whose value on the actual positive primary-kernel class is zero.

Source: actual positive primary-kernel integer-two witness and native kernel subtype.
-/
theorem positiveTransportKernelClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positiveTransportKernelClass n = 0 := by
  apply Subtype.ext
  exact positivePrimaryKernelClass_two_smul_zero n

/-- **The actual two-stage native first arrow has its original nonzero positive joint value.**
For every `n`, native `ULift.up` of the positive residual class maps to the
actual nonzero positive joint class, while its primary projection is zero.

Source: actual two-stage first-arrow chart and original positive residual inclusion.
-/
theorem twoStageSequence_positive_first_value (n : ℕ) :
    (jointExactHomologyTwoStageSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)).f (ULift.up (positiveResidualClass n)) =
        positiveJointClass n := rfl

/-- **The actual native two-stage short exact sequence has a nonzero first arrow.**
For every `n`, the actual positive residual input has a nonzero original
joint output, so the earned native monomorphism cannot be the zero morphism.

Source: actual positive joint value and nonzero in the native two-stage sequence.
-/
theorem twoStageSequence_first_nonzero (n : ℕ) :
    (jointExactHomologyTwoStageSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)).f ≠ 0 := by
  intro he
  let S := jointExactHomologyTwoStageSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)
  have hz := congrArg (fun f : S.X₁ ⟶ S.X₂ => f (ULift.up (positiveResidualClass n))) he
  rw [twoStageSequence_positive_first_value] at hz
  exact positiveJointClass_ne_zero n hz

/-- **The actual native two-stage primary arrow vanishes for the two identity comparisons.**
For every `n`, each original left homology vector is its own actual identity
image, so every primary quotient class is zero; this does not kill the positive secondary class.

Source: actual identity comparison values and native primary quotient zero criterion.
-/
theorem twoStageSequence_primary_zero (n : ℕ) :
    (jointExactHomologyTwoStageSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)).g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply ULift.ext
  change jointExactHomologyPrimaryProjection (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) q = 0
  refine Quotient.inductionOn' q ?_
  intro p
  change (exactCoefficientHomologyLinearMap (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)).range.mkQ p.1 = 0
  exact Submodule.Quotient.mk_eq_zero.mpr
    ⟨p.1, exactCoefficientHomologyLinearMap_id leftRetract originalIntegralComplex (n + 1) p.1⟩

/-- **The actual integral twice-transport kernel module is genuinely nonflat.**
For every `n`, its original nonzero positive class is killed by the regular
integer scalar two, contradicting native regular-scalar injectivity for a flat module.

Source: actual positive transport-kernel nonzero/scalar witnesses and native flat-module theorem.
-/
theorem positiveTransportKernelModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ
      ((jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
        leftRetract twiceComplexMap (n + 1)).ker) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := (jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract twiceComplexMap (n + 1)).ker) hr
  change Function.Injective (fun q :
    (jointExactHomologyPrimaryKernelMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract twiceComplexMap (n + 1)).ker => (2 : ℤ) • q) at hi
  exact positiveTransportKernelClass_ne_zero n
    (hi ((positiveTransportKernelClass_two_smul_zero n).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.JointExactHomologyTwoStagePositiveIntegralZModFour
