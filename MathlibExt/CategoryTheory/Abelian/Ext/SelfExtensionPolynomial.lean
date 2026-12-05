/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Category.ModuleCat.EndZModTwo
import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPowers
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.ToDFinsupp

/-!
# A computed graded self Ext polynomial ring from an actual self extension

The coefficient ring is earned by evaluating actual endomorphisms of the two-element
module. Native class precomposition and projective-middle vanishing give a bijection
in each grade. The native polynomial coefficient representation, Finsupp-to-DFinsupp
equivalence and these grade-wise bijections supply an actual additive basis equivalence.

The target multiplication remains native Ext composition. Noncommutative polynomial
evaluation defines the ring map; its coefficient images are the actual zero and unit,
so their commutation with the actual extension class is proved. Its monomial formula
agrees with the independently earned additive basis. This proves multiplicativity,
injectivity and surjectivity without assuming a polynomial-algebra identification,
a commutative target ring or a periodic injective model.
-/

noncomputable section

universe u w

open CategoryTheory Abelian
open scoped DirectSum

namespace ModuleCat

variable (R : Type u) [Ring R] [Module R (ZMod 2)] [HasExt.{w} (ModuleCat.{0} R)]

local notation "Q" => ModuleCat.of R (ZMod 2)

private noncomputable def coefficientEquiv : ZMod 2 ≃+* Ext.{w} Q Q 0 :=
  (zmodTwoEndRingEquiv R).symm.trans (Ext.mk₀RingEquiv (X := Q))

/-- The actual coefficient ring embeds into the native total self Ext ring via the
computed endomorphism ring and the native degree-zero ring embedding. -/
noncomputable def zmodTwoSelfExtCoefficientHom :
    ZMod 2 →+* ⨁ n : ℕ, Ext.{w} Q Q n :=
  (DirectSum.ofZeroRingHom (fun n : ℕ => Ext.{w} Q Q n)).comp
    (coefficientEquiv R).toRingHom

private theorem coefficientHom_apply (c : ZMod 2) :
    zmodTwoSelfExtCoefficientHom R c =
      DirectSum.of (fun n : ℕ => Ext.{w} Q Q n) 0 (coefficientEquiv R c) := rfl

/-- The characteristic-two relation is proved from the actual coefficient ring map
and its unit law, rather than supplied as an assumption on the target ring. -/
theorem zmodTwoSelfExt_two_eq_zero : (2 : ⨁ n : ℕ, Ext.{w} Q Q n) = 0 := by
  have h := (zmodTwoSelfExtCoefficientHom R).map_natCast 2
  have hc : (2 : ZMod 2) = 0 := by decide
  rw [hc, map_zero] at h
  exact h.symm

section Extension

variable {P : ModuleCat.{0} R} (i : Q ⟶ P) (p : P ⟶ Q) (w₀ : i ≫ p = 0)
variable (hS : (ShortComplex.mk i p w₀).ShortExact)

/-- Native polynomial evaluation at the actual homogeneous extension class. The
target can be noncommutative: the actual two coefficient images commute with the
generator, as proved from the coefficient map. -/
noncomputable def selfExtensionPolynomialHom :
    Polynomial (ZMod 2) →+* ⨁ n : ℕ, Ext.{w} Q Q n :=
  Polynomial.eval₂RingHom' (zmodTwoSelfExtCoefficientHom R)
    (DirectSum.of (fun n : ℕ => Ext.{w} Q Q n) 1 hS.extClass)
    (by
      intro c
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases hc with rfl | rfl <;> simp)

/-- The monomial formula uses the actual coefficient map and native extension-class
powers in the independently defined target ring. -/
@[simp]
theorem selfExtensionPolynomialHom_monomial (n : ℕ) (c : ZMod 2) :
    selfExtensionPolynomialHom R i p w₀ hS (Polynomial.monomial n c) =
      zmodTwoSelfExtCoefficientHom R c *
        (DirectSum.of (fun k : ℕ => Ext.{w} Q Q k) 1 hS.extClass) ^ n := by
  change (Polynomial.monomial n c).eval₂ (zmodTwoSelfExtCoefficientHom R)
    (DirectSum.of (fun k : ℕ => Ext.{w} Q Q k) 1 hS.extClass) = _
  exact Polynomial.eval₂_monomial _ _

section ProjectiveMiddle

variable [Projective P] (hf : ∀ f : P ⟶ Q, i ≫ f = 0)

private noncomputable def polynomialBasisEquiv :
    Polynomial (ZMod 2) ≃+ ⨁ n : ℕ, Ext.{w} Q Q n :=
  (finsuppAddEquivDFinsupp (ι := ℕ) (M := ZMod 2)).trans
    (DFinsupp.mapRange.addEquiv fun n =>
      (coefficientEquiv R).toAddEquiv.trans
        (Ext.selfExtensionPowerAddEquiv i p w₀ hS hf n))

private theorem polynomialBasisEquiv_monomial (n : ℕ) (c : ZMod 2) :
    polynomialBasisEquiv R i p w₀ hS hf (Polynomial.monomial n c) =
      DirectSum.of (fun k : ℕ => Ext.{w} Q Q k) n
        (Ext.selfExtensionPowerAddEquiv i p w₀ hS hf n (coefficientEquiv R c)) := by
  simp [polynomialBasisEquiv, Polynomial.monomial, DirectSum.of]

private theorem polynomialHom_eq_basis (f : Polynomial (ZMod 2)) :
    selfExtensionPolynomialHom R i p w₀ hS f = polynomialBasisEquiv R i p w₀ hS hf f := by
  refine Polynomial.induction_on' f (fun f g hf' hg' => ?_) (fun n c => ?_)
  · rw [map_add, map_add, hf', hg']
  · rw [selfExtensionPolynomialHom_monomial, polynomialBasisEquiv_monomial,
      coefficientHom_apply]
    exact (Ext.of_selfExtensionPowerAddEquiv i p w₀ hS hf n (coefficientEquiv R c)).symm

/-- The actual self extension computes the total graded self Ext ring as the
polynomial ring over the earned two-element coefficient ring. The target product
is native Ext composition; the additive basis and noncommutative evaluation agree. -/
noncomputable def selfExtensionPolynomialRingEquiv :
    Polynomial (ZMod 2) ≃+* ⨁ n : ℕ, Ext.{w} Q Q n :=
  { polynomialBasisEquiv R i p w₀ hS hf with
    map_mul' := by
      intro f g
      calc
        polynomialBasisEquiv R i p w₀ hS hf (f * g) =
            selfExtensionPolynomialHom R i p w₀ hS (f * g) :=
          (polynomialHom_eq_basis R i p w₀ hS hf (f * g)).symm
        _ = selfExtensionPolynomialHom R i p w₀ hS f *
            selfExtensionPolynomialHom R i p w₀ hS g :=
          (selfExtensionPolynomialHom R i p w₀ hS).map_mul f g
        _ = polynomialBasisEquiv R i p w₀ hS hf f *
            polynomialBasisEquiv R i p w₀ hS hf g := by
          rw [polynomialHom_eq_basis R i p w₀ hS hf f,
            polynomialHom_eq_basis R i p w₀ hS hf g] }

/-- The computed ring equivalence retains the actual monomial formula. This includes
the independently earned scalar relation and every homogeneous extension-class power. -/
@[simp]
theorem selfExtensionPolynomialRingEquiv_monomial (n : ℕ) (c : ZMod 2) :
    selfExtensionPolynomialRingEquiv R i p w₀ hS hf (Polynomial.monomial n c) =
      zmodTwoSelfExtCoefficientHom R c *
        (DirectSum.of (fun k : ℕ => Ext.{w} Q Q k) 1 hS.extClass) ^ n := by
  change polynomialBasisEquiv R i p w₀ hS hf (Polynomial.monomial n c) = _
  rw [← polynomialHom_eq_basis R i p w₀ hS hf,
    selfExtensionPolynomialHom_monomial]

/-- The polynomial generator is the actual class of the supplied short exact row,
placed in native degree one. -/
@[simp]
theorem selfExtensionPolynomialRingEquiv_X :
    selfExtensionPolynomialRingEquiv R i p w₀ hS hf Polynomial.X =
      DirectSum.of (fun k : ℕ => Ext.{w} Q Q k) 1 hS.extClass := by
  rw [← Polynomial.monomial_one_one_eq_X, selfExtensionPolynomialRingEquiv_monomial]
  simp

end ProjectiveMiddle
end Extension

end ModuleCat
