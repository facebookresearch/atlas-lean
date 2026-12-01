/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorTranslation

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorTranslation`. -/

open CategoryTheory MonoidalCategory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisSchemeOperatorTranslationTest

#check @galoisConjugatePoint
#check @galoisSchemeOperatorOver
#check @galoisSchemeOperator_comm_mulRight

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))

/-- The underlying morphism of schemes of `galoisSchemeOperatorOver` is `galoisSchemeOperator`. -/
example (σ : K ≃ₐ[k] K) :
    (galoisSchemeOperatorOver K A σ).left = galoisSchemeOperator A.model K σ := rfl

/-- Item 1 of the page, both halves: `α` commutes with `n_{A_K}` and twists translations. -/
example (σ : K ≃ₐ[k] K) (n : ℤ)
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
    galoisSchemeOperator A.model K σ ≫ ((A.baseChange (fieldMap k K)).multiplication n).left =
        ((A.baseChange (fieldMap k K)).multiplication n).left ≫ galoisSchemeOperator A.model K σ ∧
      (GrpObj.mulRight (galoisConjugatePoint K A σ b)).hom.left ≫
          galoisSchemeOperator A.model K σ =
        galoisSchemeOperator A.model K σ ≫ (GrpObj.mulRight b).hom.left :=
  ⟨galoisSchemeOperator_comm_multiplication K A σ n, galoisSchemeOperator_comm_mulRight K A σ b⟩

end GaloisSchemeOperatorTranslationTest
