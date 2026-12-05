/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationComparison

/-!
# The chosen geometric comparison on a product of diagram localizations

The two original diagram maps act through the chosen Reedy functor on both inputs.
The target inverts pairs of pointwise weak maps by native simplicial tensor preservation,
actual geometric realization and the original CGWH product tensorator. The specified
comparison then descends, with its two original weighted projections in the canonical charts.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar geometricTensorIso geometricTensorIso_natural geometricComparison_hom
    geometricGenerator)

namespace SSet.DerivedNativeRealizationTensor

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

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "F" => SSet.toCGWH

/-- The actual chosen simplicial comparison followed by the original geometric tensorator. -/
def geometricForward (X Y : SimplicialObject SSet.{v}) :
    SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj Y))) ⟶
      (F).obj (realization.obj ((Q).obj X)) ⨯ (F).obj (realization.obj ((Q).obj Y)) :=
  (F).map (comparison d X Y) ≫
    (geometricTensorIso (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom

/-- Naturality before localization, on both original maps and their actual Q maps. -/
theorem geometricForward_naturality {X X' Y Y' : SimplicialObject SSet.{v}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.toCGWH.{u, v}.map (realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g))) ≫
        geometricForward d X' Y' =
      geometricForward d X Y ≫ Limits.prod.map
        ((F).map (realization.map ((Q).map f))) ((F).map (realization.map ((Q).map g))) := by
  rw [geometricForward, geometricForward, ← (F).map_comp_assoc, comparison_naturality,
    (F).map_comp_assoc, geometricTensorIso_natural, Category.assoc]

include hfib tc cof_cof cof_triv hcof in
/-- The actual product map of the geometric images of two weak maps is weak. -/
theorem cgwh_prod_map_mem_weak {A A' B B' : SSet.{v}} (f : A ⟶ A') (g : B ⟶ B')
    (hf : weakEquivalences SSet.{v} f) (hg : weakEquivalences SSet.{v} g) :
    CGWH.weakHomotopyEquivalences.{u, v}
      (Limits.prod.map (SSet.toCGWH.{u, v}.map f) ((F).map g)) := by
  let W := CGWH.weakHomotopyEquivalences.{u, v}
  let _ : W.RespectsIso := inferInstanceAs
    ((TopCat.weakHomotopyEquivalences.inverseImage CGWH.cgwhToTop.{u, v}).RespectsIso)
  have hw : W (SSet.toCGWH.{u, v}.map (f ⊗ₘ g)) :=
    toCGWH_map_weak_of_cofibrant hfib _
      (tensor_mem_weakEquivalences tc cof_cof cof_triv hcof f g hf hg
        (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)
        (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)
  exact (W.arrow_mk_iso_iff (Arrow.isoMk (geometricTensorIso.{u, v} A B)
    (geometricTensorIso.{u, v} A' B') (geometricTensorIso_natural.{u, v} f g).symm)).mp hw

/-- The ordinary binary product functor on the original CGWH products and projections. -/
def cgwhPairProduct : CGWH.{u, v} × CGWH.{u, v} ⥤ CGWH.{u, v} where
  obj X := X.1 ⨯ X.2
  map f := Limits.prod.map f.1 f.2
  map_id X := by
    apply Limits.prod.hom_ext <;> simp
  map_comp f g := by
    apply Limits.prod.hom_ext <;> simp

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]

/-- Tensor the two chosen replacements, replace again, realize twice, and localize. -/
def geometricSource : (SimplicialObject SSet.{v} × SimplicialObject SSet.{v}) ⥤ H :=
  (Q).prod (Q) ⋙ tensor _ ⋙ (Q) ⋙ realization ⋙ (F) ⋙ loc

/-- Realize each of the original chosen replacements, take their CGWH product, and localize. -/
def geometricTarget : (SimplicialObject SSet.{v} × SimplicialObject SSet.{v}) ⥤ H :=
  ((Q) ⋙ realization ⋙ (F)).prod ((Q) ⋙ realization ⋙ (F)) ⋙ cgwhPairProduct ⋙ loc

/-- The exact forward map of the earlier chosen geometric comparison. -/
theorem localizedGeometricComparison_hom_forward (X Y : SimplicialObject SSet.{v}) :
    (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom =
      loc.map (geometricForward d X Y) := by
  rw [localizedGeometricComparison_hom, geometricComparison_hom, geometricForward,
    ← loc.map_comp, ← Functor.map_comp_assoc]
  rfl

/-- The prior pointwise isomorphisms are natural in both original diagrams. -/
def geometricOriginalPairIso : geometricSource d loc ≅ geometricTarget d loc :=
  NatIso.ofComponents
    (fun X => localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X.1 X.2)
    (fun f => by
      rw [localizedGeometricComparison_hom_forward, localizedGeometricComparison_hom_forward]
      have h := congrArg (fun k => loc.map k) (geometricForward_naturality.{u, v} d f.1 f.2)
      simp only [Functor.map_comp] at h
      exact h)

include hfib tc sk cof_cof cof_triv hcof in
/-- The actual realized product inverts pairs of pointwise weak diagram maps. -/
theorem geometricTarget_inverts :
    (diagramWeak.prod diagramWeak).IsInvertedBy (geometricTarget d loc) := by
  intro X Y f hf
  change IsIso (loc.map (Limits.prod.map
    ((F).map (realization.map ((Q).map f.1))) ((F).map (realization.map ((Q).map f.2)))))
  apply Localization.inverts loc (CGWH.weakHomotopyEquivalences.{u, v})
  exact cgwh_prod_map_mem_weak hfib tc cof_cof cof_triv hcof _ _
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f.1 hf.1)
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f.2 hf.2)

include hfib tc sk cof_cof cof_triv hcof in
/-- The exact source has the same weak-inversion property by the original comparison. -/
theorem geometricSource_inverts :
    (diagramWeak.prod diagramWeak).IsInvertedBy (geometricSource d loc) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (geometricOriginalPairIso hfib d tc sk cof_cof cof_triv hcof loc)).2
      (geometricTarget_inverts hfib d tc sk cof_cof cof_triv hcof loc)

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "sourceWeak" => geometricSource_inverts hfib d tc sk cof_cof cof_triv hcof loc
local notation "targetWeak" => geometricTarget_inverts hfib d tc sk cof_cof cof_triv hcof loc

/-- Descend the exact source along the product localization. -/
abbrev geometricSourceLift : D × D ⥤ H :=
  Localization.lift (geometricSource d loc) sourceWeak (dl.prod dl)

/-- Descend the exact target along the product localization. -/
abbrev geometricTargetLift : D × D ⥤ H :=
  Localization.lift (geometricTarget d loc) targetWeak (dl.prod dl)

/-- The source chart is the actual factorization of its localization lift. -/
abbrev geometricSourceFac :
    dl.prod dl ⋙ geometricSourceLift hfib d tc sk cof_cof cof_triv hcof loc dl ≅
      geometricSource d loc := Localization.fac _ sourceWeak (dl.prod dl)

/-- The target chart is the actual factorization of its localization lift. -/
abbrev geometricTargetFac :
    dl.prod dl ⋙ geometricTargetLift hfib d tc sk cof_cof cof_triv hcof loc dl ≅
      geometricTarget d loc := Localization.fac _ targetWeak (dl.prod dl)

/-- The original chosen-Q geometric comparison descends to the product of diagram localizations. -/
def descendedGeometricComparison : geometricSourceLift hfib d tc sk cof_cof cof_triv hcof loc dl ≅
    geometricTargetLift hfib d tc sk cof_cof cof_triv hcof loc dl :=
  Localization.liftNatIso (dl.prod dl) (diagramWeak.prod diagramWeak) _ _ _ _
    (geometricOriginalPairIso hfib d tc sk cof_cof cof_triv hcof loc)

local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The descended component retains the exact original chosen comparison and its two charts. -/
theorem descendedGeometricComparison_hom_app (X Y : SimplicialObject SSet.{v}) :
    (desc).hom.app (dl.obj X, dl.obj Y) =
      (sFac).hom.app (X, Y) ≫
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
      (tFac).inv.app (X, Y) :=
  Localization.liftNatTrans_app (dl.prod dl) (diagramWeak.prod diagramWeak) _ _ _ _
    (geometricOriginalPairIso hfib d tc sk cof_cof cof_triv hcof loc).hom (X, Y)

/-- The descended first projection on the original geometric weight and chosen coefficients. -/
theorem descendedGeometricComparison_generator_fst (X Y : SimplicialObject SSet.{v})
    (i : SimplexCategory) :
    loc.map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (sFac).inv.app (X, Y) ≫ (desc).hom.app (dl.obj X, dl.obj Y) ≫
      (tFac).hom.app (X, Y) ≫ loc.map Limits.prod.fst =
    loc.map (Limits.prod.map (𝟙 ((F).obj (SSet.stdSimplex.obj i)))
      ((F).map (CartesianMonoidalCategory.fst (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj X) i) := by
  rw [descendedGeometricComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact localizedGeometricComparison_generator_fst hfib d tc sk cof_cof cof_triv hcof loc X Y i

/-- The descended second projection on that same original weighted generator. -/
theorem descendedGeometricComparison_generator_snd (X Y : SimplicialObject SSet.{v})
    (i : SimplexCategory) :
    loc.map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (sFac).inv.app (X, Y) ≫ (desc).hom.app (dl.obj X, dl.obj Y) ≫
      (tFac).hom.app (X, Y) ≫ loc.map Limits.prod.snd =
    loc.map (Limits.prod.map (𝟙 ((F).obj (SSet.stdSimplex.obj i)))
      ((F).map (CartesianMonoidalCategory.snd (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj Y) i) := by
  rw [descendedGeometricComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact localizedGeometricComparison_generator_snd hfib d tc sk cof_cof cof_triv hcof loc X Y i

end SSet.DerivedNativeRealizationTensor
