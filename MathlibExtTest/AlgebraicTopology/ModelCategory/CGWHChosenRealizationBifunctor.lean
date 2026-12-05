/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationBifunctor

/-!
# The original geometric comparison in the canonical product localization

Check naturality on two original diagram maps, inversion of those maps when they are
pointwise weak, and both generator projections through the literal factorization maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar geometricGenerator)
open SSet.DerivedNativeRealizationTensor
open scoped CategoryTheory.Prod

namespace CGWHChosenRealizationBifunctorTest

variable [ModelCategory SSet.{v}]
  (hfib : fibrations SSet.{v} = SSet.modelCategoryQuillen.J.{v}.rlp)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{v} κ)
  {U : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v}} (tc : scalar.{v} ⊣₂ U)
  {V : SSet.{v} → SSet.{v} ⥤ SSet.{v}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{v} i →
      cofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{v} i →
      trivialCofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{v} = monomorphisms SSet.{v})

local notation "loc" => MorphismProperty.Q CGWH.weakHomotopyEquivalences
local notation "dl" => MorphismProperty.Q diagramWeak
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- Both arbitrary original maps occur in the unlocalized naturality square. -/
theorem original_naturality {X X' Y Y' : SimplicialObject SSet.{v}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.toCGWH.{u, v}.map (realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g))) ≫
        geometricForward d X' Y' =
      geometricForward d X Y ≫ Limits.prod.map
        (SSet.toCGWH.map (realization.map ((Q).map f)))
        (SSet.toCGWH.map (realization.map ((Q).map g))) :=
  geometricForward_naturality d f g

include hfib tc sk cof_cof cof_triv hcof in
/-- Both actual composites invert the pair of weak maps before the inputs are localized. -/
theorem invert_original_pair {X X' Y Y' : SimplicialObject SSet.{v}}
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : diagramWeak f) (hg : diagramWeak g) :
    IsIso ((geometricSource d loc).map ((f, g) : (X, Y) ⟶ (X', Y'))) ∧
      IsIso ((geometricTarget d loc).map ((f, g) : (X, Y) ⟶ (X', Y'))) :=
  ⟨geometricSource_inverts hfib d tc sk cof_cof cof_triv hcof loc _ ⟨hf, hg⟩,
    geometricTarget_inverts hfib d tc sk cof_cof cof_triv hcof loc _ ⟨hf, hg⟩⟩

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    (loc).map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (sFac).inv.app (X, Y) ≫ (desc).hom.app ((dl).obj X, (dl).obj Y) ≫
      (tFac).hom.app (X, Y) ≫ (loc).map Limits.prod.fst =
    (loc).map (Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj (SSet.stdSimplex.obj i)))
      (SSet.toCGWH.map
        (CartesianMonoidalCategory.fst (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj X) i) :=
  descendedGeometricComparison_generator_fst hfib d tc sk cof_cof cof_triv hcof loc dl X Y i

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    (loc).map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (sFac).inv.app (X, Y) ≫ (desc).hom.app ((dl).obj X, (dl).obj Y) ≫
      (tFac).hom.app (X, Y) ≫ (loc).map Limits.prod.snd =
    (loc).map (Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj (SSet.stdSimplex.obj i)))
      (SSet.toCGWH.map
        (CartesianMonoidalCategory.snd (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj Y) i) :=
  descendedGeometricComparison_generator_snd hfib d tc sk cof_cof cof_triv hcof loc dl X Y i

end CGWHChosenRealizationBifunctorTest
