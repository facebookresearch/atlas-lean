/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalResolutionRingMaps
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalResolutionFibres
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A nonflat coefficient over a polynomial ring with zero divisors

The actual ring is `ZMod 4[X]`, whose nonzero constant two has square
zero. The scalar `X` is regular, and the native coefficient module is
`ZMod 4` restricted through evaluation at zero. It is explicitly not flat.

The existing canonical and native chosen projective resolutions have
nonzero original first Tor and Ext classes, comparison- and coefficient-
compatible readers, and zero higher groups. The principal left and right
quotients have native projective dimension exactly one. Every module,
resolution, scalar map and cohomology class uses native constructors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ModuleCat.RegularElement CochainComplex.HomComplex

namespace MathlibExtTest.RegularPrincipalResolutionZModFour

abbrev k := ZMod 4
abbrev R := Polynomial k
def evaluation : R →+* k := Polynomial.evalRingHom 0
instance coefficientModule : Module R k := Module.compHom k evaluation
instance rightCoefficientModule : Module Rᵐᵒᵖ k := Module.compHom k evaluation.op
def N : ModuleCat.{0} R := ModuleCat.of R k
def M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ k

theorem X_leftRegular : IsLeftRegular (Polynomial.X : R) := by
  intro p q h
  apply Polynomial.ext
  intro n
  have hn := congrArg (fun f : R => f.coeff (n + 1)) h
  simpa only [Polynomial.coeff_X_mul] using hn

theorem X_rightRegular : IsRightRegular (Polynomial.X : R) := by
  intro p q h
  apply X_leftRegular
  simpa only [mul_comm] using h

theorem X_regular : IsRegular (Polynomial.X : R) := ⟨X_leftRegular, X_rightRegular⟩

theorem constantTwo_ne_zero : (Polynomial.C (2 : k) : R) ≠ 0 := by
  intro h
  have hh := congrArg (fun p : R => p.coeff 0) h
  norm_num at hh

theorem constantTwo_square_zero : (Polynomial.C (2 : k) : R) ^ 2 = 0 := by
  rw [pow_two, ← Polynomial.C_mul]
  norm_num

theorem X_smul_one_zero : (Polynomial.X : R) • (1 : k) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]

theorem X_smul_two_zero : (Polynomial.X : R) • (2 : k) = 0 := by
  change evaluation Polynomial.X * (2 : k) = 0
  simp [evaluation]

theorem right_action_X_zero : coefficientRightAction R Polynomial.X M = 0 := by
  apply AddMonoidHom.ext
  intro m
  change (m : k) * evaluation Polynomial.X = 0
  simp [evaluation]

theorem left_action_X_zero : coefficientAction R Polynomial.X N = 0 := by
  apply AddMonoidHom.ext
  intro n
  change evaluation Polynomial.X * (n : k) = 0
  simp [evaluation]

/-- Native flatness would make the actual regular scalar action injective, contradicting `X*1=0`. -/
theorem coefficient_not_flat : ¬ Module.Flat R k := by
  intro h
  letI := h
  have hi : IsSMulRegular k (Polynomial.X : R) :=
    Module.Flat.isSMulRegular_of_isRegular X_regular
  have hh : (1 : k) = 0 := hi (by rw [X_smul_one_zero, smul_zero])
  exact one_ne_zero hh

theorem X_no_leftInverse : ¬ ∃ p : R, p * Polynomial.X = 1 := by
  rintro ⟨p, hp⟩
  have hh := congrArg evaluation hp
  simp [evaluation] at hh

theorem X_no_rightInverse : ¬ ∃ p : R, Polynomial.X * p = 1 := by
  rintro ⟨p, hp⟩
  have hh := congrArg evaluation hp
  simp [evaluation] at hh

/-- The actual right principal quotient has dimension one over the zero-divisor ring. -/
theorem right_dimension_one : projectiveDimension (quotient.{0, 0} R Polynomial.X) = 1 :=
  quotient_projectiveDimension_eq_one R Polynomial.X X_leftRegular X_no_leftInverse

/-- The actual left principal quotient has the same native dimension without a domain assumption. -/
theorem left_dimension_one : projectiveDimension (leftQuotient.{0, 0} R Polynomial.X) = 1 :=
  leftQuotient_projectiveDimension_eq_one R Polynomial.X X_rightRegular X_no_rightInverse

abbrev P : ProjectiveResolution (quotient.{0, 0} R Polynomial.X) :=
  ModuleCat.RegularElement.projectiveResolution R Polynomial.X X_leftRegular
abbrev Q : ProjectiveResolution (quotient.{0, 0} R Polynomial.X) :=
  CategoryTheory.projectiveResolution (quotient.{0, 0} R Polynomial.X)
abbrev L : ProjectiveResolution (leftQuotient.{0, 0} R Polynomial.X) :=
  CategoryTheory.projectiveResolution (leftQuotient.{0, 0} R Polynomial.X)

/-- The actual native identity lift between the two supplied projective resolutions. -/
def canonicalToChosen : ProjectiveResolution.Hom P Q (𝟙 _) where
  hom := ProjectiveResolution.lift (𝟙 _) P Q
  hom_f_zero_comp_π_f_zero := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      ProjectiveResolution.lift_commutes_zero (𝟙 _) P Q

def torCanonical := rightTorResolutionClass R N Polynomial.X X_leftRegular P
  (1 : k) X_smul_one_zero
def torChosen := rightTorResolutionClass R N Polynomial.X X_leftRegular Q
  (1 : k) X_smul_one_zero
def extCanonical := rightExtResolutionClass R M Polynomial.X X_leftRegular P (1 : k)
def extChosen := rightExtResolutionClass R M Polynomial.X X_leftRegular Q (1 : k)
def leftExtChosen := leftExtResolutionClass R N Polynomial.X X_rightRegular L (1 : k)

/-- The actual tensor-complex comparison carries the same positive coefficient class. -/
theorem actual_tor_comparison : rightTorResolutionMap R N P Q canonicalToChosen torCanonical =
    torChosen :=
  rightTorResolutionMap_identity_class R N Polynomial.X X_leftRegular P Q
    canonicalToChosen (1 : k) X_smul_one_zero

/-- The actual Hom-complex comparison acts contravariantly on the same original Ext class. -/
theorem actual_ext_comparison : rightExtResolutionMap R M P Q canonicalToChosen extChosen =
    extCanonical :=
  rightExtResolutionMap_identity_class R M Polynomial.X X_leftRegular P Q canonicalToChosen (1 : k)

theorem torChosen_read : (rightTorResolutionOneIso R N Polynomial.X X_leftRegular Q).hom
    torChosen = ⟨(1 : k), X_smul_one_zero⟩ :=
  rightTorResolutionClass_read R N Polynomial.X X_leftRegular Q (1 : k) X_smul_one_zero

theorem torChosen_ne_zero : torChosen ≠ 0 := by
  intro h
  have hh := torChosen_read
  rw [h, map_zero] at hh
  exact (one_ne_zero : (1 : k) ≠ 0) (congrArg Subtype.val hh).symm

theorem extChosen_ne_zero : extChosen ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (rightExtResolutionClass_eq_zero_iff R M Polynomial.X X_leftRegular Q 1).1 h
  rw [right_action_X_zero] at hm
  exact (one_ne_zero : (1 : k) ≠ 0) hm.symm

theorem leftExtChosen_ne_zero : leftExtChosen ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (leftExtResolutionClass_eq_zero_iff R N Polynomial.X X_rightRegular L 1).1 h
  change coefficientAction R Polynomial.X N n = 1 at hn
  rw [left_action_X_zero] at hn
  exact (one_ne_zero : (1 : k) ≠ 0) hn.symm

/-- Every compatible identity lift has the same actual tensor-homology map. -/
theorem tor_comparison_independent (ψ : ProjectiveResolution.Hom P Q (𝟙 _)) :
    rightTorResolutionMap R N P Q ψ = rightTorResolutionMap R N P Q canonicalToChosen :=
  rightTorResolutionMap_eq_of_same_lift R N P Q ψ canonicalToChosen

/-- Every compatible identity lift has the same actual Hom-cohomology map. -/
theorem ext_comparison_independent (ψ : ProjectiveResolution.Hom P Q (𝟙 _)) :
    rightExtResolutionMap R M P Q ψ = rightExtResolutionMap R M P Q canonicalToChosen :=
  rightExtResolutionMap_eq_of_same_lift R M P Q ψ canonicalToChosen

def twoN : N ⟶ N := (2 : ℤ) • 𝟙 N
def twoM : M ⟶ M := (2 : ℤ) • 𝟙 M

theorem twoN_one : twoN.hom (1 : k) = (2 : k) := by
  change (2 : ℤ) • (1 : k) = (2 : k)
  norm_num

theorem twoN_two : twoN.hom (2 : k) = 0 := by
  change (2 : ℤ) • (2 : k) = 0
  norm_num

theorem twoM_one : twoM.hom (1 : k) = (2 : k) := by
  change (2 : ℤ) • (1 : k) = (2 : k)
  norm_num

theorem twoM_two : twoM.hom (2 : k) = 0 := by
  change (2 : ℤ) • (2 : k) = 0
  norm_num

theorem actual_tor_coefficient : rightTorResolutionCoefficientMap R N Polynomial.X Q twoN
    torChosen =
      rightTorResolutionClass R N Polynomial.X X_leftRegular Q (2 : k) X_smul_two_zero := by
  simpa only [torChosen, twoN_one] using rightTorResolutionCoefficientMap_class R N Polynomial.X
    X_leftRegular Q (1 : k) X_smul_one_zero twoN

theorem actual_ext_coefficient : rightExtResolutionCoefficientMap R M Polynomial.X Q twoM
    extChosen = rightExtResolutionClass R M Polynomial.X X_leftRegular Q (2 : k) := by
  simpa only [extChosen, twoM_one] using rightExtResolutionCoefficientMap_class R M Polynomial.X
    X_leftRegular Q (1 : k) twoM

theorem actual_tor_two_twice_zero : rightTorResolutionCoefficientMap R N Polynomial.X Q twoN
    (rightTorResolutionClass R N Polynomial.X X_leftRegular Q (2 : k) X_smul_two_zero) = 0 := by
  have h := rightTorResolutionCoefficientMap_class R N Polynomial.X X_leftRegular Q
    (2 : k) X_smul_two_zero twoN
  simpa only [twoN_two, rightTorResolutionClass_zero] using h

theorem actual_ext_two_twice_zero : rightExtResolutionCoefficientMap R M Polynomial.X Q twoM
    (rightExtResolutionClass R M Polynomial.X X_leftRegular Q (2 : k)) = 0 := by
  have h := rightExtResolutionCoefficientMap_class R M Polynomial.X X_leftRegular Q (2 : k) twoM
  simpa only [twoM_two, rightExtResolutionClass_zero] using h

/-- The first application of the noninvertible coefficient map still has a nonzero Tor class. -/
theorem torChosen_two_ne_zero :
    rightTorResolutionClass R N Polynomial.X X_leftRegular Q (2 : k) X_smul_two_zero ≠ 0 := by
  intro h
  have hh := rightTorResolutionClass_read R N Polynomial.X X_leftRegular Q
    (2 : k) X_smul_two_zero
  rw [h, map_zero] at hh
  have hz := (congrArg Subtype.val hh).symm
  norm_num at hz

/-- The first application of the same coefficient map also has a nonzero Ext model class. -/
theorem extChosen_two_ne_zero :
    rightExtResolutionClass R M Polynomial.X X_leftRegular Q (2 : k) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (rightExtResolutionClass_eq_zero_iff R M Polynomial.X X_leftRegular Q 2).1 h
  rw [right_action_X_zero] at hm
  norm_num at hm

/-- Actual higher right tensor homology is zero although the original coefficient is not flat. -/
theorem higher_tor_zero (n : ℕ) : IsZero (rightTorResolutionGroup R N Polynomial.X Q (n + 2)) :=
  isZero_rightTorResolution_succ_succ R N Polynomial.X X_leftRegular Q n

theorem higher_right_ext_zero (n : ℕ) (e : Ext (quotient.{0, 0} R Polynomial.X) M (n + 2)) :
    e = 0 := quotientExt_succ_succ_eq_zero R Polynomial.X X_leftRegular M n e

theorem higher_left_ext_zero (n : ℕ) (e : Ext (leftQuotient.{0, 0} R Polynomial.X) N (n + 2)) :
    e = 0 := leftQuotientExt_succ_succ_eq_zero R Polynomial.X X_rightRegular N n e

theorem higher_right_hom_classes_zero (n : ℕ)
    (x : rightExtResolutionGroup R M Polynomial.X Q (n + 2)) : x = 0 :=
  rightExtResolution_succ_succ_eq_zero R M Polynomial.X X_leftRegular Q n x

theorem higher_left_hom_classes_zero (n : ℕ)
    (x : leftExtResolutionGroup R N Polynomial.X L (n + 2)) : x = 0 :=
  leftExtResolution_succ_succ_eq_zero R N Polynomial.X X_rightRegular L n x

theorem higher_left_tor_zero (n : ℕ) : IsZero (leftTorResolutionGroup R M Polynomial.X L (n + 2)) :=
  isZero_leftTorResolution_succ_succ R M Polynomial.X X_rightRegular L n

end MathlibExtTest.RegularPrincipalResolutionZModFour
