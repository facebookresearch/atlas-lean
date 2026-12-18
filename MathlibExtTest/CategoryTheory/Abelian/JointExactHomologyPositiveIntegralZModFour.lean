/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyOriginalCriteria
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyGraphQuotient
public import MathlibExtTest.CategoryTheory.Abelian.CoefficientHomologyPositiveIntegralZModFour
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A genuine nonflat integral joint-homology obstruction

Two actual identity exact functors act on the original integral coefficient
complex over ZMod four. Their individual homology maps are surjective, but the
joint diagonal misses the actual pair consisting of the published nonzero
positive class and zero. That pair gives nonzero classes in both earned joint
cokernel models. Integer two kills those classes, and the native regular-scalar
criterion proves that the actual joint homology-image quotient is nonflat.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.CoefficientObstructionIntegralZModFour
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour

namespace MathlibExtTest.JointExactHomologyPositiveIntegralZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The original integral complex has its actual identity/identity joint comparison.**
For `R=ZMod 4`, the original `leftRetract` and `originalIntegralComplex`, every
degree `n+1` uses the two native identity exact homology maps over the coefficient ring ℤ.

Source: actual joint exact homology product map on the published positive integral complex.
-/
def diagonalMap (n : ℕ) :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex →ₗ[ℤ]
    ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) :=
  jointExactHomologyLinearMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)

/-- **The actual identity/identity joint map retains the original same-source diagonal.**
For every `n` and original native homology vector `h`, the actual value is `(h,h)`.

Source: earned native identity exact homology coordinate of the actual joint graph.
-/
theorem diagonalMap_apply (n : ℕ)
    (h : (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) :
    diagonalMap n h = (h, h) := by
  change jointExactHomologyLinearMap (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) h = (h, h)
  rw [jointExactHomology_identity_apply, exactCoefficientHomologyLinearMap_id]

/-- **Each individual actual identity homology comparison is surjective.**
For every `n`, the original identity comparison has the same vector as a source
witness, even though the joint map must use that witness in both coordinates.

Source: actual native identity exact homology law on the original integral coefficient complex.
-/
theorem individualMap_surjective (n : ℕ) :
    Function.Surjective (exactCoefficientHomologyLinearMap (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1)) := by
  intro h
  exact ⟨h, exactCoefficientHomologyLinearMap_id leftRetract originalIntegralComplex (n + 1) h⟩

/-- **The actual joint identity comparison detects every original integral homology vector.**
For every `n`, its first coordinate is the original identity, so injectivity is
earned without a faithfulness or target-detection assumption.

Source: actual native identity/exact graph injectivity.
-/
theorem diagonalMap_injective (n : ℕ) : Function.Injective (diagonalMap n) :=
  jointExactHomology_identity_injective (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)

/-- **The actual target pair retains one nonzero positive integral class and zero.**
For every `n`, the first coordinate is the published native `positiveHomologyClass n`
of the original coefficient complex, and the second coordinate is its actual zero vector.

Source: the actual positive integral native homology class and original product module.
-/
def positivePair (n : ℕ) :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex :=
  (positiveHomologyClass n, 0)

/-- **The original positive/zero pair has no source under the actual joint diagonal.**
For every `n`, a shared source would equal the nonzero positive class in its
first coordinate and equal zero in its second coordinate, a contradiction.

Source: actual same-source diagonal values and the published nonzero positive integral class.
-/
theorem positivePair_not_range (n : ℕ) : positivePair n ∉ (diagonalMap n).range := by
  rintro ⟨h, hh⟩
  rw [diagonalMap_apply] at hh
  have h₁ : h = positiveHomologyClass n := congrArg Prod.fst hh
  have h₂ : h = 0 := congrArg Prod.snd hh
  exact positiveHomologyClass_ne_zero n (h₁.symm.trans h₂)

/-- **The actual joint comparison is not surjective despite individual identity surjectivity.**
For every `n`, the original positive/zero pair has no common source homology vector.

Source: the earned original positive pair outside the actual diagonal range.
-/
theorem diagonalMap_not_surjective (n : ℕ) : ¬ Function.Surjective (diagonalMap n) := by
  intro hs
  obtain ⟨h, hh⟩ := hs (positivePair n)
  exact positivePair_not_range n ⟨h, hh⟩

/-- **The original positive/zero pair gives its actual joint homology-image quotient class.**
For every `n`, this is native quotient projection modulo the actual identity/identity
joint range, retaining the original positive native homology vector.

Source: actual original joint comparison range and native submodule quotient projection.
-/
def positiveCokernelClass (n : ℕ) :
    ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) ⧸
        (diagonalMap n).range :=
  Submodule.Quotient.mk (positivePair n)

/-- **The actual joint homology-image quotient class of the original positive pair is nonzero.**
For every `n`, zero would put its original pair in the actual diagonal range.

Source: native quotient zero criterion and the earned original no-common-source obstruction.
-/
theorem positiveCokernelClass_ne_zero (n : ℕ) : positiveCokernelClass n ≠ 0 := by
  intro he
  exact positivePair_not_range n (Submodule.Quotient.mk_eq_zero.mp he)

/-- **Integer two kills the actual nonzero joint homology-image quotient class.**
For every `n`, scalar two kills the published positive integral class and the
original zero coordinate, and native quotient projection preserves that scalar action.

Source: actual positive integer scalar witness and native linear quotient projection.
-/
theorem positiveCokernelClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positiveCokernelClass n = 0 := by
  have hp : (2 : ℤ) • positivePair n = 0 :=
    Prod.ext (positiveHomologyClass_two_smul_zero n) (smul_zero (2 : ℤ))
  change (2 : ℤ) • (diagonalMap n).range.mkQ (positivePair n) = 0
  rw [← (diagonalMap n).range.mkQ.map_smul (2 : ℤ) (positivePair n), hp, map_zero]

/-- **The actual graph quotient reads the negative original positive class.**
For every `n`, the identity/exact graph quotient sends the class of `(h,0)` to
`0-h`, preserving the actual difference-reader sign for `h=positiveHomologyClass n`.

Source: earned graph-quotient representative formula and actual identity exact homology law.
-/
theorem positiveCokernelClass_graph_value (n : ℕ) :
    jointExactHomologyGraphQuotientEquiv (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveCokernelClass n) =
        -positiveHomologyClass n := by
  change jointExactHomologyGraphQuotientEquiv (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (Submodule.Quotient.mk (positivePair n)) = _
  rw [jointExactHomologyGraphQuotientEquiv_mk, exactCoefficientHomologyLinearMap_id]
  exact zero_sub _

/-- **The actual positive integral cycles give the original joint target cycle pair.**
For every `n`, the first component is the actual `positiveCycle n` and the second
is zero in the same original integral coefficient cycle module.

Source: actual original positive integral cycle and the identity/identity target cycle product.
-/
def positiveCyclePair (n : ℕ) :
    coefficientCycles leftRetract originalIntegralComplex (n + 1) ×
      coefficientCycles leftRetract originalIntegralComplex (n + 1) :=
  (positiveCycle n, 0)

/-- **The original positive cycle pair gives its actual product-boundary/shared-image quotient.**
For every `n`, the quotient uses product boundaries and the one original
identity/identity cycle image, rather than two independently chosen source cycles.

Source: actual original joint cycle-span quotient on the positive integral coefficient complex.
-/
def positiveCycleQuotientClass (n : ℕ) :
    (coefficientCycles leftRetract originalIntegralComplex (n + 1) ×
      coefficientCycles leftRetract originalIntegralComplex (n + 1)) ⧸
        jointExactHomologyCokernelSpan (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
          leftRetract originalIntegralComplex (n + 1) :=
  Submodule.Quotient.mk (positiveCyclePair n)

/-- **The actual joint cycle quotient chart reads the original positive homology quotient class.**
For every `n`, the earned joint cokernel chart sends the original positive/zero
cycle pair to the actual class of `(positiveHomologyClass n,0)` modulo the joint range.

Source: actual joint cokernel representatives and original native cycle-class zero preservation.
-/
theorem positiveCycleQuotientClass_value (n : ℕ) :
    jointExactHomologyCokernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
      leftRetract originalIntegralComplex (n + 1) (positiveCycleQuotientClass n) =
        positiveCokernelClass n := by
  change jointExactHomologyCokernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1) (Submodule.Quotient.mk (positiveCyclePair n)) = _
  rw [jointExactHomologyCokernelEquiv_mk]
  change Submodule.Quotient.mk
    ((coefficientCycleClass leftRetract originalIntegralComplex (n + 1)).hom (positiveCycle n),
      (coefficientCycleClass leftRetract originalIntegralComplex (n + 1)).hom 0) =
    Submodule.Quotient.mk (positivePair n)
  rw [map_zero] <;> rfl

/-- **The actual positive joint cycle-span quotient class is nonzero.**
For every `n`, its earned cokernel chart is the actual nonzero original positive
homology-image quotient class, so it cannot be a product-boundary/shared-image class.

Source: actual joint cokernel chart and the original no-common-source positive obstruction.
-/
theorem positiveCycleQuotientClass_ne_zero (n : ℕ) : positiveCycleQuotientClass n ≠ 0 := by
  intro he
  have hv := congrArg (jointExactHomologyCokernelEquiv
    (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (n + 1)) he
  rw [positiveCycleQuotientClass_value, map_zero] at hv
  exact positiveCokernelClass_ne_zero n hv

/-- **Integer two kills the actual nonzero positive joint cycle-span quotient class.**
For every `n`, the earned linear cokernel chart transports the original
integer-two zero action without adding a flatness or scalar-faithfulness assumption.

Source: actual joint cokernel chart linearity and the original positive quotient scalar witness.
-/
theorem positiveCycleQuotientClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positiveCycleQuotientClass n = 0 := by
  apply (jointExactHomologyCokernelEquiv (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (n + 1)).injective
  rw [map_smul, positiveCycleQuotientClass_value, positiveCokernelClass_two_smul_zero, map_zero]

/-- **The actual integral joint homology-image quotient is genuinely nonflat.**
For every `n`, its original nonzero positive quotient class is killed by the
regular integer scalar two, contradicting native regular-scalar injectivity for flat modules.

Source: actual positive quotient nonzero/scalar witnesses and native flat-module scalar theorem.
-/
theorem positiveCokernelModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ
      (((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
        (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) ⧸
          (diagonalMap n).range) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) ⧸
        (diagonalMap n).range) hr
  change Function.Injective (fun z :
    ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex ×
      (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) ⧸
        (diagonalMap n).range => (2 : ℤ) • z) at hi
  exact positiveCokernelClass_ne_zero n
    (hi ((positiveCokernelClass_two_smul_zero n).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.JointExactHomologyPositiveIntegralZModFour
