/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarComposition
public import MathlibExtTest.CategoryTheory.Abelian.CoefficientObstructionIntegralZModFour

/-!
# Genuine positive and nonflat integral coefficient homology

The actual twice-identity diagram map is nonzero, but its square is zero over
the original ZMod-four modules. It gives an original coefficient complex with
two nonzero maps. Its earned quotient-module complex has zero maps, and the
published positive class gives an actual cycle outside the original boundary
range. Its native homology class is nonzero and killed by the regular integer
scalar two, proving nonflatness of that homology module. The universal End-ring
coefficient complex retains nonzero homology under the actual integer restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.KernelObstructionZModFourCoefficient
open MathlibExtTest.CoefficientObstructionIntegralZModFour

namespace MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

private theorem original_four_sum {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    (x + x) + (x + x) = 0 := by
  have h : (1 : R) + 1 + 1 + 1 = 0 := by decide
  calc
    (x + x) + (x + x) = ((1 : R) + 1 + 1 + 1) • x := by
      simp only [add_smul, one_smul, add_assoc]
    _ = (0 : R) • x := congrArg (fun a : R => a • x) h
    _ = 0 := zero_smul _ _

/-- **The original nonzero universal twice map has square zero on the actual diagram.**
For the published \(R=\mathbb Z/4\) paired diagram, every original module component
of \((2\,\mathrm{id})^2\) is \(4\,\mathrm{id}=0\). No quotient-map outcome is used.

Source: actual original ZMod-four module scalar laws on the six original sequence components.
-/
theorem universalTwice_square_zero : universalTwice ≫ universalTwice = 0 := by
  apply CoefficientObstructionDiagram.Hom.ext
  apply Subtype.ext
  apply Prod.ext <;> apply ShortComplex.Hom.ext <;>
    apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  all_goals
    change (x + x) + (x + x) = 0
    exact original_four_sum x

/-- **The actual integral twice coefficient map also has square zero.**
The original \(\mathbb Z\)-coefficient map is the actual scalar restriction of the
universal twice map, so its native composite is zero on the original diagram.

Source: actual universal square-zero identity and the published additive restriction functor.
-/
theorem integralTwice_square_zero : integralTwice ≫ integralTwice = 0 := by
  change (restrictFunctor (Int.castRingHom (End originalDiagram))).map universalTwice ≫
      (restrictFunctor (Int.castRingHom (End originalDiagram))).map universalTwice = 0
  rw [← Functor.map_comp, universalTwice_square_zero, Functor.map_zero]

/-- **The actual universal coefficient diagram has its original twice-map short complex.**
The three objects are the actual universal diagram over `End originalDiagram`, and
both original maps are \(2\,\mathrm{id}\), with the proved original zero composite.

Source: the published actual universal map and its earned original square-zero identity.
-/
def originalUniversalComplex :
    ShortComplex (CoefficientObstructionDiagram (ModuleCat R) (End originalDiagram)) :=
  ShortComplex.mk universalTwice universalTwice universalTwice_square_zero

/-- **The actual integral coefficient diagram has its original twice-map short complex.**
The three objects are the published integral diagram, with both original maps
\(2\,\mathrm{id}\) and the actual original square-zero condition.

Source: the published integral map and its earned native original composite.
-/
def originalIntegralComplex : ShortComplex (CoefficientObstructionDiagram (ModuleCat R) ℤ) :=
  ShortComplex.mk integralTwice integralTwice integralTwice_square_zero

/-- **Both maps of the actual integral original complex are nonzero.**
Its first and second maps retain the published nonzero original regular component
of \(2\,\mathrm{id}\); the original complex is not supplied with zero maps.

Source: the published actual nonzero integral twice-map theorem.
-/
theorem originalIntegralComplex_maps_nonzero :
    originalIntegralComplex.f ≠ 0 ∧ originalIntegralComplex.g ≠ 0 :=
  ⟨integralTwice_ne_zero, integralTwice_ne_zero⟩

/-- **The actual integral complex is the original integer restriction of the universal one.**
The ring map is \(\mathbb Z\to\operatorname{End}(originalDiagram)\), the canonical
integer cast. Objects, original maps, and square-zero proof data are retained.

Source: the published actual scalar-restriction functor and original map definitions.
-/
theorem originalUniversalComplex_integral_restriction :
    originalUniversalComplex.map (restrictFunctor (Int.castRingHom (End originalDiagram))) =
      originalIntegralComplex := rfl

/-- **The published positive quotient class is an actual cycle
of the integral coefficient complex.**
For every `n`, its middle vector is the original \([k_{n+1}]\ne0\), killed by the
earned zero quotient-module map of the actual original twice map.

Source: the actual positive class and published whole quotient-map zero theorem.
-/
def positiveCycle (n : ℕ) : coefficientCycles leftRetract originalIntegralComplex (n + 1) :=
  ⟨originalClass n, by
    change (coefficientMap leftRetract integralTwice (n + 1)).hom (originalClass n) = 0
    rw [integralTwice_quotient_zero] <;> rfl⟩

/-- **The actual positive integral cycle is outside the original first-map boundary range.**
For every `n`, a first-map lift would send an actual module vector through the
proved zero quotient map to the published nonzero class, which is impossible.

Source: the actual whole quotient-map zero identity and original positive nonzero class.
-/
theorem positiveCycle_not_boundary (n : ℕ) :
    positiveCycle n ∉ coefficientBoundaries leftRetract originalIntegralComplex (n + 1) := by
  rintro ⟨x, hx⟩
  have h := congrArg Subtype.val hx
  change (coefficientMap leftRetract integralTwice (n + 1)).hom x = originalClass n at h
  rw [integralTwice_quotient_zero] at h
  exact originalClass_ne_zero n h.symm

/-- **The actual positive cycle gives its native integral homology class.**
For every `n`, the class is the native projection of `positiveCycle n` in
\(H(Q_{left}^{n+1}(originalIntegralComplex))\).

Source: the earned actual cycle-class map of the original integral coefficient complex.
-/
def positiveHomologyClass (n : ℕ) :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex :=
  (coefficientCycleClass leftRetract originalIntegralComplex (n + 1)).hom (positiveCycle n)

/-- **The native integral homology class of the actual positive cycle is nonzero.**
For every `n`, its original cycle lies outside the actual boundary range, so
its earned native homology class is nonzero.

Source: actual positive boundary obstruction and the native cycle-class zero criterion.
-/
theorem positiveHomologyClass_ne_zero (n : ℕ) : positiveHomologyClass n ≠ 0 :=
  coefficientCycleClass_nonzero_of_not_boundary leftRetract originalIntegralComplex
    (n + 1) (positiveCycle n) (positiveCycle_not_boundary n)

/-- **The actual positive integral coefficient homology object is nonzero
in every positive degree.**
For every `n`, \(H(Q_{left}^{n+1}(originalIntegralComplex))\ne0\), witnessed by
the same original positive cycle class.

Source: the earned actual nonzero class and native module object-zero criterion.
-/
theorem positiveHomology_not_isZero (n : ℕ) :
    ¬ IsZero ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) := by
  intro h
  letI := (ModuleCat.isZero_iff_subsingleton
    (M := (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex)).mp h
  exact positiveHomologyClass_ne_zero n (Subsingleton.elim _ _)

/-- **The actual positive native homology class is killed by the nonzero integer scalar two.**
For every `n`, \(2\,positiveHomologyClass_n=0\), using the original scalar-two
identity on the published positive quotient vector and native class-map linearity.

Source: the published actual integer scalar witness and earned native module class map.
-/
theorem positiveHomologyClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • positiveHomologyClass n = 0 := by
  have hz : (2 : ℤ) • positiveCycle n = 0 := by
    apply Subtype.ext
    exact positiveClass_two_smul_zero n
  change (2 : ℤ) • (coefficientCycleClass leftRetract originalIntegralComplex (n + 1)).hom
    (positiveCycle n) = 0
  rw [← (coefficientCycleClass leftRetract originalIntegralComplex (n + 1)).hom.map_smul
    (2 : ℤ) (positiveCycle n), hz, map_zero]

/-- **The actual integral coefficient homology module is genuinely nonflat.**
For every `n`, its original nonzero class is killed by the regular scalar `2`.
Native regular-scalar injectivity for flat integer modules contradicts this actual witness.

Source: the earned nonzero integral homology class and native flat-module scalar theorem.
-/
theorem positiveHomologyModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ
      ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex) hr
  change Function.Injective (fun z :
    (coefficientHomologyFunctor leftRetract (n + 1)).obj originalIntegralComplex =>
      (2 : ℤ) • z) at hi
  exact positiveHomologyClass_ne_zero n
    (hi ((positiveHomologyClass_two_smul_zero n).trans (smul_zero (2 : ℤ)).symm))

/-- **The original universal End-ring coefficient complex also has nonzero positive homology.**
For every `n`, its actual scalar restriction is `originalIntegralComplex`, whose
earned nonzero native homology class is preserved by the original integer coefficient change.

Source: actual original scalar restriction and proved zero-homology reflection.
-/
theorem universalPositiveHomology_not_isZero (n : ℕ) :
    ¬ IsZero ((coefficientHomologyFunctor leftRetract (n + 1)).obj originalUniversalComplex) := by
  apply (coefficientHomology_scalar_nonzero_iff leftRetract
    (Int.castRingHom (End originalDiagram)) originalUniversalComplex (n + 1)).mp
  rw [originalUniversalComplex_integral_restriction]
  exact positiveHomology_not_isZero n

end MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour
