/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import MathlibExt.CategoryTheory.Triangulated.SpectralObject.FullSubcategory
public import MathlibExt.CategoryTheory.Triangulated.SpectralObject.IndexChange
public import MathlibExt.Algebra.Homology.SpectralObject.E2CoreInt

/-!
# Finite Postnikov intervals and bounded-below right derivation

For an arbitrary object `X` of the derived category, the finite interval
`τ≥a τ<b X` lies in the bounded-below derived category. The native Postnikov
spectral object therefore restricts and lifts to that category. Applying `R⁺F`
and native cohomology gives a spectral object and an E₂ cohomological spectral
sequence without a boundedness assumption on `X`.

The page-two readout is the actual cohomology of `R⁺F(τ≥q τ<q+1 X)`.
This construction does not assert a weak filtration on an unbounded derived
target or identify that target with a product total complex.
-/

@[expose] public section

namespace DerivedCategory.FinitePostnikov

open CategoryTheory Category Limits Pretriangulated ComposableArrows

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The finite Postnikov interval `τ≥a τ<b` as a functor into `D⁺(C)`. -/
@[implicit_reducible]
noncomputable def intervalFunctor (a b : ℤ) :
    DerivedCategory C ⥤ DerivedCategory.Plus C :=
  TStructure.t.plus.lift (TStructure.t.truncGELT a b)
    (fun X ↦ ⟨a, inferInstance⟩)

/-- The interval projection is the native lower-truncation unit applied
after the upper truncation. -/
noncomputable def intervalProjection (a b : ℤ) :
    TStructure.t.truncLT b ⟶ intervalFunctor (C := C) a b ⋙ DerivedCategory.Plus.ι :=
  Functor.whiskerLeft (TStructure.t.truncLT b) (TStructure.t.truncGEπ a)

/-- The interval projection commutes with every morphism of derived objects. -/
@[reassoc]
lemma intervalProjection_naturality (a b : ℤ)
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    (TStructure.t.truncLT b).map f ≫ (intervalProjection a b).app Y =
      (intervalProjection a b).app X ≫
        DerivedCategory.Plus.ι.map ((intervalFunctor a b).map f) :=
  (intervalProjection a b).naturality f

instance (X : DerivedCategory C) (a b : ℤ) :
    ((intervalFunctor a b).obj X).IsGE a := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  change TStructure.t.IsGE ((TStructure.t.truncGELT a b).obj X) a
  infer_instance

instance (X : DerivedCategory C) (a b : ℤ) :
    ((intervalFunctor a b).obj X).IsLE (b - 1) := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
  change TStructure.t.IsLE ((TStructure.t.truncGELT a b).obj X) (b - 1)
  dsimp [CategoryTheory.Triangulated.TStructure.truncGELT]
  infer_instance

/-- The native Postnikov spectral object, restricted to finite integer
indices and lifted to the bounded-below derived category. -/
noncomputable def spectralObjectFunctor :
    DerivedCategory C ⥤ CategoryTheory.Triangulated.SpectralObject
      (DerivedCategory.Plus C) ℤ :=
  CategoryTheory.Triangulated.SpectralObject.liftFullSubcategoryFunctor
    TStructure.t.plus
    (TStructure.t.spectralObjectFunctor ⋙
      CategoryTheory.Triangulated.SpectralObject.precompFunctor
        (WithBotTop.coe_monotone.functor : ℤ ⥤ EInt))
    (fun X D ↦ by
      refine ⟨D.obj 0, ?_⟩
      change TStructure.t.IsGE
        ((TStructure.t.eTruncGE.obj (D.obj 0 : EInt)).obj
          ((TStructure.t.eTruncLT.obj (D.obj 1 : EInt)).obj X)) (D.obj 0)
      exact TStructure.t.isGE_eTruncGE_obj_obj _ _ le_rfl _)

/-- Each interval of the lifted spectral object is the corresponding
finite Postnikov interval, with the same underlying derived object. -/
noncomputable def intervalIso (X : DerivedCategory C)
    (a b : ℤ) (hab : a ≤ b) :
    ((spectralObjectFunctor (C := C)).obj X).ω₁.obj (mk₁ (homOfLE hab)) ≅
      (intervalFunctor a b).obj X :=
  ObjectProperty.isoMk (Iso.refl _)

/-- The connecting triangle for three comparable finite cutoffs. -/
noncomputable def triangle (X : DerivedCategory C) (a b c : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) : Triangle (DerivedCategory.Plus C) :=
  ((spectralObjectFunctor (C := C)).obj X).triangle (homOfLE hab) (homOfLE hbc)

/-- The finite-cutoff triangle is distinguished in `D⁺(C)`. -/
lemma triangle_distinguished (X : DerivedCategory C) (a b c : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) : triangle X a b c hab hbc ∈ distTriang _ :=
  ((spectralObjectFunctor (C := C)).obj X).triangle_distinguished _ _

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- Apply the native triangulated right derived functor to the finite
Postnikov spectral object. -/
noncomputable def rightDerivedFunctor :
    DerivedCategory C ⥤ CategoryTheory.Triangulated.SpectralObject
      (DerivedCategory.Plus D) ℤ :=
  spectralObjectFunctor ⋙ F.rightDerivedFunctorPlus.mapTriangulatedSpectralObject ℤ

/-- The cohomological spectral object of the derived finite intervals.
Its connecting maps are the native homology sequences of their triangles. -/
noncomputable def cohomologyFunctor :
    DerivedCategory C ⥤ CategoryTheory.Abelian.SpectralObject D ℤ :=
  rightDerivedFunctor F ⋙
    CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) ℤ

/-- The interval-cohomology readout retains the actual finite interval
and the native right derived functor. -/
noncomputable def cohomologyIntervalIso (X : DerivedCategory C)
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    (((cohomologyFunctor F).obj X).H n).obj (mk₁ (homOfLE hab)) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj ((intervalFunctor a b).obj X)) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).shift n).mapIso
    (F.rightDerivedFunctorPlus.mapIso (intervalIso X a b hab))

/-- The E₂ cohomological spectral sequence of the finite derived
Postnikov intervals of an arbitrary derived object. -/
noncomputable def spectralSequence (X : DerivedCategory C) :
    CategoryTheory.SpectralSequence D
      (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  ((cohomologyFunctor F).obj X).spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt

/-- Page two is the native cohomology of the derived adjacent
Postnikov interval, in the original degree `p+q`. -/
noncomputable def pageTwoIso (X : DerivedCategory C) (pq : ℤ × ℤ) :
    ((spectralSequence F X).page 2).X pq ≅
      (DerivedCategory.Plus.homologyFunctor D (pq.1 + pq.2)).obj
        (F.rightDerivedFunctorPlus.obj ((intervalFunctor pq.2 (pq.2 + 1)).obj X)) :=
  ((cohomologyFunctor F).obj X).spectralSequenceFirstPageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt pq
      pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl ≪≫
    cohomologyIntervalIso F X pq.2 (pq.2 + 1) (by omega) (pq.1 + pq.2)

end DerivedCategory.FinitePostnikov
