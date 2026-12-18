/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientHomologyZeroCriterion
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramFaithfulness
public import MathlibExtTest.CategoryTheory.Abelian.CoefficientHomologyPositiveIntegralZModFour

/-!
# Actual independent-world exact coefficient maps with a nonflat integral source

The exact functor is native module ULift from the original ZMod-four category
in universe zero to its category in universe one. The original twice coefficient
map remains nonzero by actual diagram faithfulness. Its target quotient action
kills the actual image of the published source class by the original naturality
square. The source native homology class has a nonzero lifted integral vector
killed by two, giving an actual nonflat source module. No nonzero target Ext or
homology image is assumed or asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.KernelObstructionZModFourCoefficient
open MathlibExtTest.CoefficientObstructionIntegralZModFour
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour

namespace MathlibExtTest.ExactCoefficientIndependentWorldZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives
local instance : HasExt.{1} (ModuleCat.{1} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual exact functor changes the original ZMod-four module carrier universe.**
For \(R=\mathbb Z/4\), the functor is native
\(ModuleCat^0(R)\to ModuleCat^1(R)\), module ULift with its actual faithful exact instances.

Source: native module ULift functor with finite-limit and finite-colimit preservation.
-/
abbrev actualExactFunctor : ModuleCat.{0} R ⥤ ModuleCat.{1} R :=
  ModuleCat.uliftFunctor.{1, 0} R

/-- **Actual faithful exact transport keeps the original integral twice diagram map nonzero.**
The source is the published original integral diagram, and the target map is its
native exact coefficient image under the actual universe-changing functor.

Source: published nonzero original map and proved faithful exact coefficient-diagram transport.
-/
theorem mapped_original_twice_nonzero : exactCoefficientMap actualExactFunctor integralTwice ≠ 0 :=
  exactCoefficientMap_ne_zero actualExactFunctor integralTwice integralTwice_ne_zero

/-- **The actual original positive quotient class has its native independent-world target image.**
For every `n`, the vector is the actual exact quotient image of the published
\([k_{n+1}]\) in the mapped integral coefficient diagram; no nonzero target outcome is supplied.

Source: the actual native exact coefficient quotient linear map.
-/
def targetQuotientImage (n : ℕ) :
    coefficientObject (leftRetract.map actualExactFunctor)
      (exactCoefficientObject actualExactFunctor integralDiagram) (n + 1) :=
  exactCoefficientLinearMap actualExactFunctor leftRetract integralDiagram (n + 1)
    (originalClass n)

/-- **The nonzero original mapped twice diagram kills the actual target quotient image.**
For every `n`, the mapped original coefficient action annihilates `targetQuotientImage n`,
by the actual exact coefficient square and published source quotient zero identity.

Source: original exact coefficient naturality and the actual source scalar-map witness.
-/
theorem mapped_twice_kills_targetQuotientImage (n : ℕ) :
    (coefficientMap (leftRetract.map actualExactFunctor)
        (exactCoefficientMap actualExactFunctor integralTwice) (n + 1)).hom
      (targetQuotientImage n) = 0 := by
  have h := exactCoefficientLinearMap_naturality actualExactFunctor leftRetract
    integralTwice (n + 1) (originalClass n)
  change exactCoefficientLinearMap actualExactFunctor leftRetract integralDiagram (n + 1)
      ((coefficientMap leftRetract integralTwice (n + 1)).hom (originalClass n)) =
    (coefficientMap (leftRetract.map actualExactFunctor)
      (exactCoefficientMap actualExactFunctor integralTwice) (n + 1)).hom
      (targetQuotientImage n) at h
  rw [integralTwice_quotient_zero, map_zero] at h
  exact h.symm

/-- **The actual positive source homology has a native common-universe lifted input.**
For every `n`, it is `up(positiveHomologyClass n)` in the native lifted integral
source homology module, with the original source Ext universe zero.

Source: the published actual positive native homology class and module ULift.
-/
def liftedHomologyInput (n : ℕ) :
    (ModuleCat.uliftFunctor.{1, 0} ℤ).obj
      ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) :=
  ULift.up (positiveHomologyClass n)

/-- **The actual lifted positive integral source homology input is nonzero.**
For every `n`, down reads the published nonzero original positive homology class.
No statement about its exact-functor target image is needed.

Source: actual positive homology nonzero witness and native ULift down/up.
-/
theorem liftedHomologyInput_nonzero (n : ℕ) : liftedHomologyInput n ≠ 0 := by
  intro h
  exact positiveHomologyClass_ne_zero n (congrArg ULift.down h)

/-- **The actual lifted positive source homology input is killed by the integer scalar two.**
For every `n`, \(2\,liftedHomologyInput_n=0\), with the same original integral scalar action.

Source: the published actual scalar-two homology identity and native ULift module action.
-/
theorem liftedHomologyInput_two_zero (n : ℕ) : (2 : ℤ) • liftedHomologyInput n = 0 := by
  apply ULift.ext
  exact positiveHomologyClass_two_smul_zero n

/-- **The actual lifted positive input has its earned independent-world native homology image.**
For every `n`, the image uses the exact functor from universe-zero ZMod-four modules
to universe-one modules and the native common-universe homology comparison.

Source: the actual independent-world native exact coefficient homology transformation.
-/
def liftedHomologyImage (n : ℕ) :
    (ModuleCat.uliftFunctor.{0, 1} ℤ).obj
      ((coefficientHomologyFunctor (leftRetract.map actualExactFunctor) (n + 1)).obj
        (originalIntegralComplex.map (exactCoefficientFunctor actualExactFunctor))) :=
  ((jointNativeExactCoefficientHomologyTransformation
    actualExactFunctor leftRetract (n + 1)).app originalIntegralComplex).hom (liftedHomologyInput n)

/-- **The actual exact homology image retains the original scalar-two annihilation.**
For every `n`, \(2\,liftedHomologyImage_n=0\), by the actual native linear comparison.
The image is not asserted nonzero.

Source: the original lifted input scalar witness and earned module homology-map linearity.
-/
theorem liftedHomologyImage_two_zero (n : ℕ) : (2 : ℤ) • liftedHomologyImage n = 0 := by
  change (2 : ℤ) •
    ((jointNativeExactCoefficientHomologyTransformation
      actualExactFunctor leftRetract (n + 1)).app originalIntegralComplex).hom
      (liftedHomologyInput n) = 0
  rw [← ((jointNativeExactCoefficientHomologyTransformation
      actualExactFunctor leftRetract (n + 1)).app originalIntegralComplex).hom.map_smul
        (2 : ℤ) (liftedHomologyInput n), liftedHomologyInput_two_zero, map_zero]

/-- **The actual common-universe integral source homology module is genuinely nonflat.**
For every `n`, its nonzero original lifted vector is killed by the regular integer
scalar two. Flatness would make that actual scalar action injective.

Source: actual lifted positive source class and native regular-scalar injectivity of flat modules.
-/
theorem liftedSourceHomologyModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ ((ModuleCat.uliftFunctor.{1, 0} ℤ).obj
      ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex)) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := (ModuleCat.uliftFunctor.{1, 0} ℤ).obj
      ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex)) hr
  change Function.Injective (fun z : (ModuleCat.uliftFunctor.{1, 0} ℤ).obj
    ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) =>
      (2 : ℤ) • z) at hi
  exact liftedHomologyInput_nonzero n
    (hi ((liftedHomologyInput_two_zero n).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.ExactCoefficientIndependentWorldZModFour
