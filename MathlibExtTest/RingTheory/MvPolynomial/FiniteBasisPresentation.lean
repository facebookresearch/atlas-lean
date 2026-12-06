/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.RingTheory.MvPolynomial.FiniteBasisPresentation

/-! # Clients for finite-basis presentations and their polynomial roots -/

open Module MvPolynomial

noncomputable section

namespace FiniteBasisPresentationTest

private def equations : Bool → MvPolynomial Bool ℤ
  | false => X false + C 2
  | true => X false * X true - C 6

private def root : {x : Bool → ℤ // IsSolution equations x} :=
  ⟨fun i ↦ if i then -3 else -2, by
    intro i
    cases i <;> simp [equations]⟩

private abbrev Q := MvPolynomial Bool ℤ ⧸ Ideal.span (Set.range equations)

private abbrev cls (p : MvPolynomial Bool ℤ) : Q := Ideal.Quotient.mk _ p

private def toInt : Q →ₐ[ℤ] ℤ :=
  (algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) ℤ).symm root

/-- Both equations are used, and the induced map evaluates representatives, not just variables. -/
example : toInt (cls (X false ^ 2 + C 3 * X true)) = -5 := by
  let polynomial : MvPolynomial Bool ℤ := X false ^ 2 + C 3 * X true
  change toInt (cls polynomial) = -5
  have h : toInt (cls polynomial) = aeval root.1 polynomial := by
    simpa only [toInt, AlgEquiv.coe_refl, id_eq] using
      algHomEquivOfQuotient_symm_apply_mk (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) root polynomial
  rw [h]
  norm_num [polynomial, root]

/-- Recover the chosen root by taking the generator images of the induced homomorphism. -/
example : algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) ℤ toInt = root :=
  (algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) ℤ).apply_symm_apply root

private def reduceModTwo : ℤ →ₐ[ℤ] ZMod 2 := Algebra.ofId ℤ _

/-- Postcomposition reduces the same two root coordinates modulo two. -/
example :
    algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) (ZMod 2) (reduceModTwo.comp toInt) =
      ⟨fun i ↦ if i then 1 else 0, by
        have h := root.2.map reduceModTwo
        have hroot : reduceModTwo ∘ root.1 = (fun i : Bool ↦ if i then 1 else 0) := by
          funext i
          cases i <;> decide
        rw [← hroot]
        exact h⟩ := by
  rw [algHomEquivOfQuotient_natural]
  apply Subtype.ext
  have h := (algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) ℤ).apply_symm_apply root
  rw [show algHomEquivOfQuotient (AlgEquiv.refl : Q ≃ₐ[ℤ] Q) ℤ toInt = root from h]
  funext i
  cases i <;> decide

private abbrev productBasis := Pi.basisFun ℤ (Fin 2)

/-- The unit of `Fin 2 → ℤ` uses both coordinate vectors, not just the first one. -/
example : productBasis.algebraPresentationRelations (.inl ()) = 1 - (X 0 + X 1) := by
  simp [Module.Basis.algebraPresentationRelations, Pi.basisFun_repr, Fin.sum_univ_two]

/-- Over `ℤ`, the multiplication equations alone admit the tuple of a zero, nonunital map. -/
example (i j : Fin 2) :
    aeval (fun _ : Fin 2 ↦ (0 : ℤ)) (productBasis.algebraPresentationRelations (.inr (i, j))) =
      0 := by
  simp [Module.Basis.algebraPresentationRelations]

/-- The unit equation rules out the same tuple. -/
example : ¬ IsSolution productBasis.algebraPresentationRelations (fun _ : Fin 2 ↦ (0 : ℤ)) := by
  intro h
  simpa [Module.Basis.algebraPresentationRelations] using h (.inl ())

/-- The construction supplies Mathlib's actual finite-presentation predicate. -/
example : Algebra.FinitePresentation ℤ (Fin 2 → ℤ) :=
  productBasis.algebraPresentation.finitePresentation_of_isFinite

private abbrev prodEquiv := productBasis.algebraPresentationEquiv

/-- The inverse records both coordinates with their actual signs. -/
example : prodEquiv.symm (fun i ↦ if i = 0 then (3 : ℤ) else -2) =
    Ideal.Quotient.mk _ (C 3 * X 0 + C (-2) * X 1) := by
  rw [Module.Basis.algebraPresentationEquiv_symm_apply]
  simp [Pi.basisFun_repr, Fin.sum_univ_two]

/-- The polynomial class of `X 0 + X 1` reconstructs `1`. -/
example : prodEquiv (Ideal.Quotient.mk _ (X 0 + X 1)) = 1 := by
  rw [Module.Basis.algebraPresentationEquiv_mk]
  simp only [map_add, aeval_X, Pi.basisFun_apply]
  funext i
  fin_cases i <;> simp

private abbrev flippedBasis := productBasis.reindex (Equiv.swap (0 : Fin 2) 1)

private abbrev productClassify := algHomEquivOfQuotient prodEquiv ℤ

private abbrev flippedClassify := algHomEquivOfQuotient flippedBasis.algebraPresentationEquiv ℤ

private def secondProjection : (Fin 2 → ℤ) →ₐ[ℤ] ℤ :=
  Pi.evalAlgHom ℤ (fun _ : Fin 2 ↦ ℤ) 1

/-- Changing the presentation by swapping the basis vectors moves the second projection's
nonzero coordinate from the second variable to the first. -/
example : (productClassify secondProjection).1 0 = 0 ∧
    ((productClassify.symm.trans flippedClassify) (productClassify secondProjection)).1 0 = 1 := by
  constructor
  · simp [secondProjection, Pi.basisFun_apply]
  · change (flippedClassify (productClassify.symm (productClassify secondProjection))).1 0 = 1
    rw [Equiv.symm_apply_apply]
    simp [secondProjection, Equiv.symm_swap, Pi.basisFun_apply]

private abbrev k₂ := ZMod 2

private abbrev dualProdBasis : Basis (Fin 1 ⊕ Fin 1) k₂ (k₂ × k₂) :=
  (Basis.singleton (Fin 1) k₂).prod (Basis.singleton (Fin 1) k₂)

private def dualBasis : Basis (Fin 1 ⊕ Fin 1) k₂ (DualNumber k₂) := dualProdBasis

@[simp] private theorem dualBasis_inl : dualBasis (.inl 0) = 1 := by
  change dualProdBasis (.inl 0) = (1, 0)
  rw [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Basis.singleton_apply]
  rfl

@[simp] private theorem dualBasis_inr : dualBasis (.inr 0) = DualNumber.eps := by
  change dualProdBasis (.inr 0) = (0, 1)
  rw [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Basis.singleton_apply]
  rfl

/-- The unit relation uses the actual left summand of the product basis. -/
example : dualBasis.algebraPresentationRelations (.inl ()) = 1 - X (.inl 0) :=
  dualBasis.algebraPresentationRelations_unit_of_eq_one dualBasis_inl

/-- The epsilon-square relation uses the right summand, also in characteristic two. -/
example : dualBasis.algebraPresentationRelations (.inr (.inr 0, .inr 0)) =
    X (.inr 0) * X (.inr 0) := by
  simp [Module.Basis.algebraPresentationRelations]

private abbrev dualEquiv := dualBasis.algebraPresentationEquiv

private abbrev augmentation : DualNumber k₂ →ₐ[k₂] k₂ := TrivSqZeroExt.fstHom k₂ k₂ k₂

private def augmentationTuple :
    {x : Fin 1 ⊕ Fin 1 → k₂ // IsSolution dualBasis.algebraPresentationRelations x} :=
  algHomEquivOfQuotient dualEquiv k₂ augmentation

/-- The right coordinate contributes zero to augmentation, without reindexing the basis. -/
example : augmentation (dualEquiv (Ideal.Quotient.mk _ (X (.inl 0) + X (.inr 0)))) = 1 := by
  rw [dualBasis.algebraPresentationEquiv_augmentation_mk augmentation dualBasis_inl (by
    rintro (i | i) hi
    · fin_cases i
      exact (hi rfl).elim
    · fin_cases i
      exact congrArg augmentation dualBasis_inr)]
  simp

/-- The augmentation has unit coordinate `1` and epsilon coordinate `0`. -/
example : augmentationTuple.1 (.inl 0) = 1 ∧ augmentationTuple.1 (.inr 0) = 0 := by
  simp [augmentationTuple, TrivSqZeroExt.fstHom_apply]

/-- The quotient inverse sends epsilon to the right generator in the actual product basis. -/
example : dualEquiv.symm (DualNumber.eps : DualNumber k₂) = Ideal.Quotient.mk _ (X (.inr 0)) := by
  apply dualEquiv.injective
  simp

/-- The lifted map kills epsilon, rather than returning the identity of the dual numbers. -/
example : (algHomEquivOfQuotient dualEquiv (DualNumber k₂)).symm
    (algHomEquivOfQuotient dualEquiv (DualNumber k₂)
      ((Algebra.ofId k₂ (DualNumber k₂)).comp augmentation)) (DualNumber.eps : DualNumber k₂) =
    0 := by
  rw [Equiv.symm_apply_apply]
  simp [TrivSqZeroExt.fstHom_apply]

/-- For the product-coordinate presentation, `simp` computes the inverse classifier at an
arbitrary element by linear extension. -/
example (x : {x : Fin 2 → ℤ // IsSolution productBasis.algebraPresentationRelations x})
    (a : Fin 2 → ℤ) : productClassify.symm x a = productBasis.constr ℤ x.1 a := by
  simp

/-- On a basis vector, the inverse classifier for the dual-number presentation gives the
corresponding coordinate of the solution. -/
example (x : {x : Fin 1 ⊕ Fin 1 → k₂ // IsSolution dualBasis.algebraPresentationRelations x})
    (i : Fin 1 ⊕ Fin 1) :
    (algHomEquivOfQuotient dualEquiv k₂).symm x (dualBasis i) = x.1 i := by
  simp

end FiniteBasisPresentationTest
