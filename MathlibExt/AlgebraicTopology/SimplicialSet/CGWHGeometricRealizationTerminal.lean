/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationProduct

/-!
# The actual localized constant zero simplex and its geometric realization are terminal

The original terminal maps into the literal constant zero simplex descend. The same chosen
strong braided geometric realization takes this terminal cone to a terminal cone via its
already computed unit isomorphism to the original CGWH point.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram realizationUnitIso)

namespace SSet.DerivedNativeRealizationTensor

/-- The literal constant zero simplex is terminal before localization. -/
def nativeUnitDiagramIsTerminal : IsTerminal unitDiagram.{v} :=
  IsTerminal.ofIso CartesianMonoidalCategory.isTerminalTensorUnit diagramUnitIso.{v}

/-- The source terminal arrows are the original tensor-unit maps in the zero-simplex chart. -/
theorem nativeUnitDiagramIsTerminal_from (X : SimplicialObject SSet.{v}) :
    nativeUnitDiagramIsTerminal.from X = CartesianMonoidalCategory.toUnit X ≫ diagramUnitIso.hom :=
  nativeUnitDiagramIsTerminal.hom_ext _ _

/-- The natural family of original arrows into the literal constant zero simplex. -/
def nativeToUnitDiagram :
    𝟭 (SimplicialObject SSet.{v}) ⟶ (Functor.const _).obj unitDiagram.{v} where
  app := nativeUnitDiagramIsTerminal.from
  naturality := fun _ _ _ => nativeUnitDiagramIsTerminal.hom_ext _ _

section Source

variable [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "E" => LocalizedDiagramTensor dl
local notation "L" => tensorLocalization dl
local notation "constC" => Functor.obj (Functor.const (SimplicialObject SSet)) unitDiagram
local notation "constE" => Functor.obj (Functor.const E) (Functor.obj L unitDiagram)

local instance constUnitLifting : Localization.Lifting (L) diagramWeak (constC ⋙ L) constE :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

/-- The original arrows to the zero-simplex diagram descend to the same localized diagrams. -/
def nativeLocalizedToUnitDiagram : 𝟭 E ⟶ constE :=
  Localization.liftNatTrans (L) diagramWeak (L) (constC ⋙ L) (𝟭 E) constE
    (Functor.whiskerRight nativeToUnitDiagram (L))

/-- These are the actual original terminal maps, not a later choice in the localization. -/
theorem nativeLocalizedToUnitDiagram_app (X : SimplicialObject SSet.{v}) :
    (nativeLocalizedToUnitDiagram dl).app ((L).obj X) =
      (L).map (nativeUnitDiagramIsTerminal.from X) := by
  have h := Localization.liftNatTrans_app (L) diagramWeak (L) (constC ⋙ L) (𝟭 E) constE
    (Functor.whiskerRight nativeToUnitDiagram (L)) X
  change (nativeLocalizedToUnitDiagram dl).app ((L).obj X) =
    𝟙 _ ≫ (L).map (nativeUnitDiagramIsTerminal.from X) ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- The image of the literal constant zero simplex is terminal in the actual diagram tensor. -/
def nativeLocalizedUnitIsTerminal : IsTerminal ((L).obj unitDiagram.{v}) :=
  IsTerminal.ofUniqueHom (fun A => (nativeLocalizedToUnitDiagram dl).app A) (fun A f => by
    have h := (nativeLocalizedToUnitDiagram dl).naturality f
    have hid : (nativeLocalizedToUnitDiagram dl).app ((L).obj unitDiagram.{v}) = 𝟙 _ :=
      (nativeLocalizedToUnitDiagram_app dl unitDiagram).trans
        ((congrArg (fun k => (L).map k) nativeUnitDiagramIsTerminal.from_self).trans ((L).map_id _))
    change f ≫ (nativeLocalizedToUnitDiagram dl).app ((L).obj unitDiagram.{v}) =
      (nativeLocalizedToUnitDiagram dl).app A ≫ 𝟙 _ at h
    rw [hid, Category.comp_id] at h
    exact (Category.comp_id f).symm.trans h)

/-- The unit of the existing localized diagram tensor has this exact terminal witness. -/
abbrev nativeLocalizedTensorUnitIsTerminal : IsTerminal (𝟙_ E) :=
  nativeLocalizedUnitIsTerminal dl

/-- The terminal witness retains the unmodified original zero-simplex arrows. -/
theorem nativeLocalizedUnitIsTerminal_from (X : SimplicialObject SSet.{v}) :
    (nativeLocalizedUnitIsTerminal dl).from ((L).obj X) =
      (L).map (nativeUnitDiagramIsTerminal.from X) :=
  nativeLocalizedToUnitDiagram_app dl X

end Source

local notation "F" => SSet.toCGWH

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
  {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]
  [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "DL" => tensorLocalization dl
local notation "CL" => CGWH.pointProductLocalization loc
local notation "P" => realization ⋙ (F) ⋙ (CL)

local notation "G" => chosenGeometricRealizationLift hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "hGM" => chosenGeometricRealizationMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "chart" => chosenGeometricNativeChart hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "facQ" => chosenGeometricRealizationFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "E" => LocalizedDiagramTensor dl
local notation "K" => CGWH.LocalizedPointProductCategory loc
local notation "U0" => Functor.obj DL unitDiagram
local notation "P0" => Functor.obj CL CGWH.point

/-- The apex isomorphism is the already verified unit of the actual chosen monoidal lift. -/
def chosenGeometricUnitPointIso : (G).obj U0 ≅ P0 := by
  letI := hGM
  exact (Functor.Monoidal.εIso G).symm

local notation "e" => chosenGeometricUnitPointIso hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The apex isomorphism uses exactly the original realized counit and zero-simplex map. -/
theorem chosenGeometricUnitPointIso_hom :
    (e).hom = (facQ).hom.app unitDiagram.{v} ≫ (CL).map (chosenGeometricUnitMap d) :=
  chosenGeometricRealization_unit_chart hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The image of the literal source unit is terminal via the actual unit isomorphism. -/
def chosenGeometricUnitIsTerminal : IsTerminal ((G).obj U0) :=
  (CGWH.localizedPointProductUnitIsTerminal loc).ofIso (e).symm

local notation "emptyE" => Functor.empty E
local notation "emptyK" => Functor.empty K

/-- The two empty diagrams are identified without changing any apex of a cone. -/
def chosenGeometricEmptyDiagramIso : emptyK ≅ emptyE ⋙ G :=
  NatIso.ofComponents (fun j => isEmptyElim j) (fun {X} _ => isEmptyElim X)

local notation "emptyIso" => chosenGeometricEmptyDiagramIso
  hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The original CGWH point cone, viewed over the same empty diagram as the actual image cone. -/
def chosenGeometricPointCone : Cone (emptyE ⋙ G) :=
  (Cone.postcompose (emptyIso).hom).obj (asEmptyCone P0)

local notation "pointCone" => chosenGeometricPointCone hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The mapped source cone and the original target point cone are isomorphic by the same unit. -/
def chosenGeometricUnitConeIso : (G).mapCone (asEmptyCone U0) ≅ pointCone :=
  Cone.ext e (fun j => isEmptyElim j)

local notation "coneIso" => chosenGeometricUnitConeIso hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The actual cone isomorphism has the specified unit map as its apex map. -/
theorem chosenGeometricUnitConeIso_hom :
    (coneIso).hom.hom = (facQ).hom.app unitDiagram.{v} ≫ (CL).map (chosenGeometricUnitMap d) :=
  chosenGeometricUnitPointIso_hom hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The literal image cone under the chosen geometric functor is a limiting empty cone. -/
def chosenGeometric_mapUnitConeIsLimit : IsLimit ((G).mapCone (asEmptyCone U0)) :=
  (isLimitChangeEmptyCone K (CGWH.localizedPointProductUnitIsTerminal loc) pointCone
    (Iso.refl _)).ofIsoLimit (coneIso).symm

/-- Read the actual image of a terminal arrow through the original chosen factorization.
The right side is localization of the original CGWH terminal arrow on the realized replacement. -/
theorem chosenGeometric_mapUnit_from (X : SimplicialObject SSet.{v}) :
    (G).map ((nativeLocalizedUnitIsTerminal dl).from ((DL).obj X)) ≫ (coneIso).hom.hom =
      (facQ).hom.app X ≫ (CL).map
        (CGWH.point_isTerminal.from (SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X)))) :=
  (CGWH.localizedPointProductUnitIsTerminal loc).hom_ext _ _

end SSet.DerivedNativeRealizationTensor
