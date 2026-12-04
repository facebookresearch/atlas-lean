/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module
public import Mathlib.Algebra.Homology.Additive

/-!
# Cochain-complex coefficient precomposition

For preadditive `C,D,E`, additive `J : C ⥤ D`, `P : C ⥤ E`, `Q : D ⥤ E` and `α : P ≅ J ⋙ Q`,
every nonnegative cochain complex `K` has the canonical isomorphism `P(K) ≅ Q(J(K))`.
Its component in degree `n` is `α.app (K.X n)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory
namespace AlgebraicTopology.CosimplicialCup
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- Let C,D,E be preadditive, J : C → D, P : C → E and Q : D → E additive functors, and α : P ≅ QJ a
natural isomorphism. For a nonnegative cochain complex K in C, complexPrecompositionIso gives
P(K) ≅ Q(J(K)), with degree-n component α_{K^n}. -/
def complexPrecompositionIso (J : C ⥤ D) [J.Additive] (P : C ⥤ E) [P.Additive]
    (Q : D ⥤ E) [Q.Additive] (α : P ≅ J ⋙ Q) (K : CochainComplex C ℕ) :
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≅
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((J.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)) :=
  (NatIso.mapHomologicalComplex α (ComplexShape.up ℕ)).app K ≪≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ Q)) (ComplexShape.up ℕ)).app K).symm

end AlgebraicTopology.CosimplicialCup
