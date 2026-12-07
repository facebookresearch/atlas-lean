/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalEvaluation

/-!
# Terminal evaluation and its chosen hom equivalence

Arbitrary original terminal-source pseudofunctors are used at independent
source and target universe levels. The target remains a weak bicategory, and
the hom equivalence retains its given inverse, unit, counit, and both triangles.
-/

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.TerminalEvaluationRegression

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wB vB uB

noncomputable section

variable {B : Type uB} [Bicategory.{wB, vB} B]
  (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)

example {η θ : ψ ⟶ φ} (Γ : η.app sourcePoint.{uT} ⟶ θ.app sourcePoint.{uT}) :
    (pointHomFunctor ψ φ).map (liftModification ψ φ Γ) = Γ := by
  exact liftModification_app ψ φ Γ

example {η θ : ψ ⟶ φ} (Γ : η ⟶ θ) :
    liftModification ψ φ ((pointHomFunctor ψ φ).map Γ) = Γ :=
  (pointHomFullyFaithful ψ φ).preimage_map Γ

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    ((originalHomInverse ψ φ).obj f).app sourcePoint.{uT} =
      𝟙 (ψ.obj sourcePoint.{uT}) ≫ f ≫ 𝟙 (φ.obj sourcePoint.{uT}) :=
  originalHomInverse_app ψ φ f

example :
    CategoryTheory.Equivalence (ψ ⟶ φ)
      (ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) := pointHomEquivalence ψ φ

example : (pointHomEquivalence ψ φ).inverse = originalHomInverse ψ φ :=
  pointHomEquivalence_inverse ψ φ

example : (pointHomEquivalence ψ φ).unitIso = originalHomUnit ψ φ := rfl

example : (pointHomEquivalence ψ φ).counitIso = originalHomCounit ψ φ := rfl

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    (originalHomCounit ψ φ).app f = λ_ (f ≫ 𝟙 (φ.obj sourcePoint.{uT})) ≪≫ ρ_ f := rfl

example (η : ψ ⟶ φ) :
    (pointHomFunctor ψ φ).map (originalHomUnitComponent ψ φ η).hom =
      ((originalHomCounit ψ φ).app ((pointHomFunctor ψ φ).obj η)).inv :=
  originalHomUnitComponent_hom ψ φ η

example (η : ψ ⟶ φ) :
    (pointHomEquivalence ψ φ).functor.map ((pointHomEquivalence ψ φ).unitIso.hom.app η) ≫
      (pointHomEquivalence ψ φ).counitIso.hom.app
        ((pointHomEquivalence ψ φ).functor.obj η) =
          𝟙 ((pointHomEquivalence ψ φ).functor.obj η) :=
  (pointHomEquivalence ψ φ).functor_unitIso_comp η

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    (pointHomEquivalence ψ φ).unitIso.hom.app ((pointHomEquivalence ψ φ).inverse.obj f) ≫
      (pointHomEquivalence ψ φ).inverse.map ((pointHomEquivalence ψ φ).counitIso.hom.app f) =
        𝟙 ((pointHomEquivalence ψ φ).inverse.obj f) :=
  (pointHomEquivalence ψ φ).unit_inverse_comp f

example :
    (Pseudofunctor.evaluationAt.{wT, vT, uT, wB, vB, uB}
      (C := B) sourcePoint.{uT}).toPseudofunctor.IsBiequivalence :=
  point_isBiequivalence.{wT, vT, uT, wB, vB, uB}

example :
    ((Pseudofunctor.evaluationAt.{wT, vT, uT, wB, vB, uB}
      (C := B) sourcePoint.{uT}).toPseudofunctor.toPrelaxFunctor.mapFunctor ψ φ).IsEquivalence :=
  (point_isBiequivalence.{wT, vT, uT, wB, vB, uB} (B := B)).localEquivalence ψ φ

example : (constantSection.{wT, vT, uT, wB, vB, uB} (B := B)).IsBiequivalence :=
  constantSection_isBiequivalence.{wT, vT, uT, wB, vB, uB}

example (x y : B) :
    ((constantSection.{wT, vT, uT, wB, vB, uB} (B := B)).toPrelaxFunctor.mapFunctor
      x y).IsEquivalence :=
  (constantSection_isBiequivalence.{wT, vT, uT, wB, vB, uB} (B := B)).localEquivalence x y

end

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.TerminalEvaluationRegression
