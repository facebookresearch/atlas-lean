/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Graded
import Mathlib.RingTheory.MvPolynomial.Homogeneous
meta import Mathlib.Tactic.NormNum

/-!
# Graded shifts and nonzero homogeneous fractions in two variables

The total-degree grading on `ℚ[x₀,x₁]` supplies the regular graded module.
Multiplication by `x₀` carries the element `x₁` from `R(0)` to `R(1)` and gives
`x₀x₁`, which is nonzero. Negative components vanish.

Localization at powers of the constant polynomial `2` has distinct representatives
`1/1` and `2/2` for the same nonzero degree-zero class. The tests consume the category,
preadditive, quotient-group and homogeneous-localization module instances directly.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory GradedModuleCat MvPolynomial
open scoped GradedModuleCat

namespace MathlibExtTest.GradedModules

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev A := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

local instance : GradedAlgebra A := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)

private abbrev regular := GradedModuleCat.gradedRingObject (𝒜 := A)
private abbrev x0 : R := MvPolynomial.X 0
private abbrev x1 : R := MvPolynomial.X 1
private abbrev two : R := MvPolynomial.C 2
private abbrev S : Submonoid R := Submonoid.powers two
private abbrev L := HomogeneousLocalizationModule (𝒜 := A) regular S

private def fractionOne : HomogeneousFraction (𝒜 := A) regular S where
  deg := 0
  m := (1 : R)
  m_mem := by
    change (1 : R) ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by norm_num)]
    exact MvPolynomial.isHomogeneous_one (σ := Fin 2) (R := ℚ)
  s := 1
  s_mem := MvPolynomial.isHomogeneous_one (σ := Fin 2) (R := ℚ)
  s_in_S := S.one_mem

private def fractionTwo : HomogeneousFraction (𝒜 := A) regular S where
  deg := 0
  m := two
  m_mem := by
    change two ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by norm_num)]
    exact MvPolynomial.isHomogeneous_C (σ := Fin 2) (R := ℚ) 2
  s := two
  s_mem := MvPolynomial.isHomogeneous_C (σ := Fin 2) (R := ℚ) 2
  s_in_S := Submonoid.mem_powers two

private abbrev classOne : L := HomogeneousLocalizationModule.mk fractionOne
private abbrev classTwo : L := HomogeneousLocalizationModule.mk fractionTwo

private lemma two_ne_zero : two ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R => p.coeff (0 : Fin 2 →₀ ℕ)) h
  norm_num [two] at hc

private lemma denominator_ne_zero (t : R) (ht : t ∈ S) : t ≠ 0 := by
  obtain ⟨n, rfl⟩ := ht
  exact pow_ne_zero n two_ne_zero

private lemma classes_equal : classOne = classTwo := by
  apply Quotient.sound
  refine ⟨1, S.one_mem, ?_⟩
  dsimp only [fractionOne, fractionTwo]
  change (1 : R) • (two • (1 : R) - (1 : R) • two) = 0
  simp only [smul_eq_mul, mul_one, one_mul, sub_self]

private lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have hrel := Quotient.exact h
  obtain ⟨t, ht, hz⟩ := hrel
  have ht0 : t = 0 := by
    dsimp only [fractionOne] at hz
    change t • ((1 : R) • (1 : R) - (1 : R) • (0 : R)) = 0 at hz
    simpa only [smul_eq_mul, one_mul, mul_zero, sub_zero, mul_one] using hz
  exact denominator_ne_zero t ht ht0

example : Category (GradedModuleCat (𝒜 := A)) := inferInstance

example : Preadditive (GradedModuleCat (𝒜 := A)) := inferInstance

example : AddCommGroup L := inferInstance

example : Module (HomogeneousLocalization A S) L := inferInstance

example : regular.carrier = R := GradedModuleCat.gradedRingObject_carrier

example : regular.grade (-1) = ⊥ := by
  rw [GradedModuleCat.gradedRingObject_grade]
  exact GradedModuleCat.gradedRingObject_grade_of_neg (-1) (by norm_num)

example (n i : ℤ) : ((GradedModuleCat.shift n).obj regular).grade i =
    regular.grade (i + n) := rfl

private def multiplyX0 :=
  GradedModuleCat.shiftRingSmulHom (𝒜 := A) 0 1
    ⟨x0, MvPolynomial.isHomogeneous_X (R := ℚ) 0⟩

example : (multiplyX0.val : R →ₗ[R] R) x1 = x0 * x1 := rfl

example : (multiplyX0.val : R →ₗ[R] R) x1 ≠ 0 := by
  change x0 * x1 ≠ 0
  apply mul_ne_zero
  · exact MvPolynomial.X_ne_zero 0
  · exact MvPolynomial.X_ne_zero 1

example : fractionOne ≠ fractionTwo := by
  intro h
  have hs := congrArg HomogeneousFraction.s h
  have hc := congrArg (fun p : R => p.coeff (0 : Fin 2 →₀ ℕ)) hs
  norm_num [fractionOne, fractionTwo, two] at hc

example : classOne = classTwo ∧ classOne ≠ 0 := ⟨classes_equal, classOne_ne_zero⟩

example : classTwo ≠ 0 := classes_equal ▸ classOne_ne_zero

example : classOne + 0 = classOne := add_zero classOne

example : (1 : HomogeneousLocalization A S) • classOne = classOne := one_smul _ _

end MathlibExtTest.GradedModules
