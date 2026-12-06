/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveEndpointComparisonClass
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive functors on endpoint homotopy classes

An additive functor maps whole short complexes of homological complexes and
their strict morphisms. Its native map on homotopies preserves both zero
endpoint restrictions. The actual mapped short-complex functor therefore
descends through Mathlib's quotient construction.

For natural chain complexes, the native singleton comparison transports the
middle augmentation to the singleton of the mapped object. A class with a
strict representative satisfying its given augmentation equation maps to a
class satisfying this actual transported equation. Transport of existing
data requires additivity; it does not reselect a projective comparison.
-/

@[expose] public section

noncomputable section

universe w v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {ι : Type w} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- The functor on relative endpoint comparison classes induced by an actual
additive functor. It maps whole short-complex objects and maps a representative
by the native short-complex functor. The quotient's identity and composition
laws supply those operations on classes. -/
@[implicit_reducible]
def endpointHomotopyFunctor (F : C ⥤ D) [F.Additive] (c : ComplexShape ι) :
    EndpointHomotopyCategory C c ⥤ EndpointHomotopyCategory D c :=
  CategoryTheory.Quotient.lift (endpointHomotopic C c)
    ((F.mapHomologicalComplex c).mapShortComplex ⋙ endpointHomotopyQuotient D c) (by
      intro S T a b hab
      rcases hab with ⟨h₁, h₃, h, hl, hr⟩
      apply CategoryTheory.Quotient.sound (endpointHomotopic D c)
      refine ⟨?_, ?_, F.mapHomotopy h, ?_, ?_⟩
      · exact congrArg (F.mapHomologicalComplex c).map h₁
      · exact congrArg (F.mapHomologicalComplex c).map h₃
      · intro i j
        change F.map (S.f.f i) ≫ F.map (h.hom i j) = 0
        rw [← F.map_comp, hl, F.map_zero]
      · intro i j
        change F.map (h.hom i j) ≫ F.map (T.g.f j) = 0
        rw [← F.map_comp, hr, F.map_zero])

end CategoryTheory.ShortComplex

namespace ChainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Let `F` be additive and give a relative comparison class with a strict
representative satisfying `a.τ₂ ≫ τ = β`. Its mapped class has the mapped
endpoints and satisfies the mapped augmentation equation after the actual
native identification `F(Z[0]) ≅ F(Z)[0]`. No preservation of projectives,
injectives or homology is required to transport this existing representative. -/
theorem map_mem_augmentedEndpointComparisonClasses
    (F : C ⥤ D) [F.Additive] (S T : ShortComplex (ChainComplex C ℕ)) {Z : C}
    (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (τ : T.X₂ ⟶ (single₀ C).obj Z) (β : S.X₂ ⟶ (single₀ C).obj Z)
    (x : (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj S ⟶
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj T)
    (hx : x ∈ augmentedEndpointComparisonClasses S T a₁ a₃ τ β) :
    (ShortComplex.endpointHomotopyFunctor F (ComplexShape.down ℕ)).map x ∈
      augmentedEndpointComparisonClasses
        (S.map (F.mapHomologicalComplex (ComplexShape.down ℕ)))
        (T.map (F.mapHomologicalComplex (ComplexShape.down ℕ)))
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map a₁)
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map a₃)
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map τ ≫
          (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app Z)
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map β ≫
          (HomologicalComplex.singleMapHomologicalComplex F
            (ComplexShape.down ℕ) 0).hom.app Z) := by
  rcases hx with ⟨a, ha₁, ha₃, haτ, hax⟩
  refine ⟨((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapShortComplex).map a,
    ?_, ?_, ?_, ?_⟩
  · exact congrArg (F.mapHomologicalComplex (ComplexShape.down ℕ)).map ha₁
  · exact congrArg (F.mapHomologicalComplex (ComplexShape.down ℕ)).map ha₃
  · change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map a.τ₂ ≫
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map τ ≫
        (HomologicalComplex.singleMapHomologicalComplex F
          (ComplexShape.down ℕ) 0).hom.app Z) = _
    rw [← Category.assoc, ← Functor.map_comp, haτ]
  · rw [← hax]
    rfl

end ChainComplex
