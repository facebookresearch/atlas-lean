/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mon.ForgetCounitRegularEpi
public import MathlibExt.CategoryTheory.Monoidal.Mon.ReflexiveFromWord
public import MathlibExt.CategoryTheory.Monoidal.TensorWordAdjunction

/-!
# The monoid adjunction induced by a lax-monoidal right adjoint

The left functor is constructed by adjoint triangle lifting from the actual
free-monoid provider and actual reflexive monoid colimits. Only the right
functor is lax monoidal; no monoidal structure on the coefficient left
functor is assumed. This supplies the monoid transport used in weak
monoidal comparisons.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Mon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C] [HasColimits C]

/-- Derive a free-monoid adjunction from the original tensor-word universal
property, with its actual degree-zero and degree-one maps. -/
theorem forgetIsRightAdjointOfClosed : (Mon.forget C).IsRightAdjoint := by
  let : ∀ (f : ℕ → C), HasCoproduct f := fun _ => inferInstance
  let : ∀ (f : (Σ _ : ℕ, ℕ) → C), HasCoproduct f := fun _ => inferInstance
  let : ∀ (M : C), PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M) :=
    fun _ => inferInstance
  let : ∀ (M : C), PreservesColimitsOfShape (Discrete ℕ) (tensorRight M) :=
    fun M => preservesColimitsOfShape_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight M)
  let : ∀ (M : C), PreservesColimitsOfShape (Discrete (Σ _ : ℕ, ℕ))
      (tensorRight M) := fun M => preservesColimitsOfShape_of_natIso
        (BraidedCategory.tensorLeftIsoTensorRight M)
  exact TensorWord.tensorWordAdjunction.isRightAdjoint

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalClosed D] [HasColimits D]
  (G : D ⥤ C) [G.LaxMonoidal] {F : C ⥤ D}

omit [BraidedCategory C] [MonoidalClosed C] [HasColimits C]
  [BraidedCategory D] [MonoidalClosed D] [HasColimits D] in
/-- The actual monoid carrier square commutes by definition. -/
theorem mapMon_forget :
    Functor.mapMon G ⋙ Mon.forget C = Mon.forget D ⋙ G := rfl

/-- Construct the monoid right-adjoint structure from the coefficient
adjunction, actual tensor-word frees, and created reflexive monoid colimits. -/
theorem laxTransportIsRightAdjoint (adj : F ⊣ G) :
    (Functor.mapMon G).IsRightAdjoint := by
  let : (Mon.forget C).IsRightAdjoint := forgetIsRightAdjointOfClosed
  let : (Mon.forget D).IsRightAdjoint := forgetIsRightAdjointOfClosed
  let : G.IsRightAdjoint := adj.isRightAdjoint
  let : HasReflexiveCoequalizers (Mon D) :=
    ReflexiveFromWord.hasReflexiveCoequalizers
  let : (Functor.mapMon G ⋙ Mon.forget C).IsRightAdjoint :=
    ((Adjunction.ofIsRightAdjoint (Mon.forget D ⋙ G)).ofNatIsoRight
      (eqToIso (mapMon_forget G).symm)).isRightAdjoint
  exact isRightAdjoint_triangle_lift (Functor.mapMon G)
    (Adjunction.ofIsRightAdjoint (Mon.forget C))
    (forgetCounitRegularEpi (Adjunction.ofIsRightAdjoint (Mon.forget C)))

/-- The actual monoid transport left functor for a coefficient adjunction
whose right functor is merely lax monoidal. -/
def laxTransportLeftFunctor (adj : F ⊣ G) : Mon C ⥤ Mon D := by
  letI : (Functor.mapMon G).IsRightAdjoint := laxTransportIsRightAdjoint G adj
  exact (Functor.mapMon G).leftAdjoint

/-- The constructed weak-monoidal transport adjunction on existing monoids. -/
def laxTransportAdjunction (adj : F ⊣ G) :
    laxTransportLeftFunctor G adj ⊣ Functor.mapMon G := by
  letI : (Functor.mapMon G).IsRightAdjoint := laxTransportIsRightAdjoint G adj
  exact Adjunction.ofIsRightAdjoint (Functor.mapMon G)

/-- The actual unit determines the scalar morphism for transported modules. -/
def laxTransportUnit (adj : F ⊣ G) (A : Mon C) :
    A ⟶ (Functor.mapMon G).obj ((laxTransportLeftFunctor G adj).obj A) :=
  (laxTransportAdjunction G adj).unit.app A

end CategoryTheory.Mon

end
