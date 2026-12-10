/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.LaxMonoidalTransport
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Composition and naturality of mixed functor transport

The native identity and composition comparisons of mapHomologicalComplex
lift to the actual mapped B operators. Tensor comparisons compose through
the original lax tensorators, and monoidal natural transformations commute
with those comparisons. No isomorphism or expected value is supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open Functor.LaxMonoidal

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- The identity functor retains every original mixed degree and B map. -/
def mapMixedComplexIdIso : (𝟭 C).mapMixedComplex ≅ 𝟭 (MixedComplex C) :=
  NatIso.ofComponents (fun M => MixedComplex.isoOfUnderlying
    ((mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).app M.underlying)
    (fun n => by simp)) (fun f => by
      apply MixedComplex.hom_ext
      exact (mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).hom.naturality f.underlying)

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- Composition retains the native chain comparison and the actual
G.map(F.map B), with no separately chosen mixed comparison. -/
def mapMixedComplexCompIso : F.mapMixedComplex ⋙ G.mapMixedComplex ≅ (F ⋙ G).mapMixedComplex :=
  NatIso.ofComponents (fun M => MixedComplex.isoOfUnderlying
    ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).app M.underlying)
    (fun n => by simp)) (fun f => by
      apply MixedComplex.hom_ext
      exact (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.down ℕ)).hom.naturality f.underlying)

@[simp] theorem mapMixedComplexCompIso_hom_underlying (M : MixedComplex C) :
    ((mapMixedComplexCompIso F G).hom.app M).underlying =
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.down ℕ)).hom.app M.underlying := rfl

@[simp] theorem mapMixedComplexCompIso_inv_underlying (M : MixedComplex C) :
    ((mapMixedComplexCompIso F G).inv.app M).underlying =
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.down ℕ)).inv.app M.underlying := rfl

end CategoryTheory.Functor

namespace MixedComplex

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
  [(curriedTensor E).Additive] [∀ X : E, ((curriedTensor E).obj X).Additive]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] [F.LaxMonoidal] [G.LaxMonoidal]

variable (M N : MixedComplex C)
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor (F.mapMixedComplexObj M).underlying (F.mapMixedComplexObj N).underlying]
  [HomologicalComplex.HasTensor ((F ⋙ G).mapMixedComplexObj M).underlying ((F ⋙ G).mapMixedComplexObj N).underlying]

/-- The tensor comparison for a composed functor is the composition of
the two actual comparisons, transported by native composition maps. -/
theorem tensorMap_comp :
    tensorHom ((Functor.mapMixedComplexCompIso F G).inv.app M)
        ((Functor.mapMixedComplexCompIso F G).inv.app N) ≫
      tensorMap G (F.mapMixedComplexObj M) (F.mapMixedComplexObj N) ≫
        G.mapMixedComplexMap (tensorMap F M N) ≫
          (Functor.mapMixedComplexCompIso F G).hom.app (tensorObj M N) =
      tensorMap (F ⋙ G) M N := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, HomologicalComplex.comp_f, tensorHom_underlying,
    tensorMap_underlying, tensorMapChain_f, Functor.mapMixedComplexCompIso_inv_underlying,
    Functor.mapMixedComplexCompIso_hom_underlying, Functor.mapMixedComplexMap_underlying,
    Category.assoc, nativeTensorHom_ι_assoc, ι_tensorMapDegree, ι_tensorMapDegree_assoc]
  simp [Functor.LaxMonoidal.comp_μ, ← G.map_comp, Category.assoc]

section NaturalTransformations

variable {F} {H : C ⥤ D} [H.Additive] [H.LaxMonoidal]
  [HomologicalComplex.HasTensor (H.mapMixedComplexObj M).underlying (H.mapMixedComplexObj N).underlying]
  (α : F ⟶ H) [α.IsMonoidal]

/-- Monoidal natural transformations intertwine the actual mixed tensor
comparisons; this uses the native μ square and the original summands. -/
theorem tensorMap_monoidal_naturality :
    tensorHom (α.mapMixedComplex.app M) (α.mapMixedComplex.app N) ≫ tensorMap H M N =
      tensorMap F M N ≫ α.mapMixedComplex.app (tensorObj M N) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, HomologicalComplex.comp_f, tensorHom_underlying,
    tensorMap_underlying, tensorMapChain_f, NatTrans.mapMixedComplex_app_underlying,
    NatTrans.mapMixedComplex_app_f, nativeTensorHom_ι_assoc, ι_tensorMapDegree,
    ι_tensorMapDegree_assoc, Category.assoc]
  rw [NatTrans.IsMonoidal.tensor_assoc, ← α.naturality]

end NaturalTransformations

end MixedComplex
