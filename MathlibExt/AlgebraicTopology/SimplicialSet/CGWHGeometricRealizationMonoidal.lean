/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationBraiding
public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationMonoidal
public import MathlibExt.Topology.Category.CGWH.LocalizedProductCoherence
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# The actual chosen geometric realization as a strong monoidal functor

The point-set structure uses the original coend and geometric product comparisons. The
factorization of the chosen lift through the unreplaced coend uses the actual generated counit.
The monoidal descent theorem applies to this factorization and the two specified tensors.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso ordinaryUnitIso realizationMonoidal
    geometricTensorIso geometricComparison geometricComparison_hom)

namespace SSet.DerivedNativeRealizationTensor

attribute [local instance] CGWH.pointProductCartesian

local notation "F" => SSet.toCGWH

/-- The point-set geometric functor uses exactly the geometric tensorator. -/
theorem toCGWH_cartesian_δ (A B : SSet.{v}) :
    letI := Functor.OplaxMonoidal.ofChosenFiniteProducts SSet.toCGWH.{u, v}
    δ SSet.toCGWH.{u, v} A B = (geometricTensorIso.{u, v} A B).hom := by
  let _ := Functor.OplaxMonoidal.ofChosenFiniteProducts SSet.toCGWH.{u, v}
  apply Limits.prod.hom_ext
  · exact (Functor.OplaxMonoidal.δ_fst SSet.toCGWH.{u, v} A B).trans
      (SSet.RealizationDiagonalGenerators.geometricTensorIso_hom_fst A B).symm
  · exact (Functor.OplaxMonoidal.δ_snd SSet.toCGWH.{u, v} A B).trans
      (SSet.RealizationDiagonalGenerators.geometricTensorIso_hom_snd A B).symm

/-- The point-set geometric unit map is the original map to the native point. -/
theorem toCGWH_cartesian_η :
    letI := Functor.OplaxMonoidal.ofChosenFiniteProducts SSet.toCGWH.{u, v}
    η SSet.toCGWH.{u, v} = geometricUnitToPoint.{u, v}.hom :=
  CGWH.point_isTerminal.hom_ext _ _

/-- The original geometric realization is strong monoidal for these point-set products. -/
@[instance_reducible]
def toCGWH_pointProductMonoidal : SSet.toCGWH.{u, v}.Monoidal := by
  letI := Functor.OplaxMonoidal.ofChosenFiniteProducts SSet.toCGWH.{u, v}
  letI : IsIso (η SSet.toCGWH.{u, v}) := toCGWH_cartesian_η.{u, v} ▸ inferInstance
  letI (A B : SSet.{v}) : IsIso (δ SSet.toCGWH.{u, v} A B) :=
    (toCGWH_cartesian_δ.{u, v} A B).symm ▸ inferInstance
  exact Functor.Monoidal.ofOplaxMonoidal SSet.toCGWH.{u, v}

/-- Strong monoidality does not change the forward point-set product comparison. -/
theorem toCGWH_pointProduct_δ (A B : SSet.{v}) :
    letI := toCGWH_pointProductMonoidal.{u, v}
    δ SSet.toCGWH.{u, v} A B = (geometricTensorIso.{u, v} A B).hom :=
  toCGWH_cartesian_δ A B

/-- The unit arrow stays the original geometric unit arrow. -/
theorem toCGWH_pointProduct_η :
    letI := toCGWH_pointProductMonoidal.{u, v}
    η SSet.toCGWH.{u, v} = geometricUnitToPoint.{u, v}.hom :=
  toCGWH_cartesian_η.{u, v}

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

omit [diagramWeak.{v}.IsMonoidal] in
include hfib tc sk cof_cof cof_triv hcof in
/-- The geometric realization of the original chosen replacement inverts weak diagram maps. -/
theorem chosenGeometricRealization_inverts : diagramWeak.IsInvertedBy ((Q) ⋙ P) := by
  intro X Y f hf
  apply Localization.inverts (CL) (CGWH.weakHomotopyEquivalences.{u, v})
  exact toCGWH_map_weak_of_cofibrant hfib _
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f hf)
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

local notation "hQ" => chosenGeometricRealization_inverts hfib d tc sk cof_cof cof_triv hcof loc

/-- The actual unary lift of `Q` followed by native coend and geometric realization. -/
abbrev chosenGeometricRealizationLift :
    LocalizedDiagramTensor dl ⥤ CGWH.LocalizedPointProductCategory loc :=
  Localization.lift ((Q) ⋙ P) hQ (DL)

local notation "G" => chosenGeometricRealizationLift hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The exact factorization of the chosen geometric realization. -/
abbrev chosenGeometricRealizationFac : (DL) ⋙ G ≅ (Q) ⋙ P :=
  Localization.fac _ hQ (DL)

local notation "facQ" => chosenGeometricRealizationFac hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The original generated counit as a natural isomorphism after geometric localization. -/
def geometricRealizedCounit : (Q) ⋙ P ≅ P :=
  NatIso.ofComponents
    (fun X => localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof (CL) X)
    (fun f => NatTrans.naturality (Functor.whiskerRight (q) P) f)

local notation "counit" => geometricRealizedCounit hfib d tc sk cof_cof cof_triv hcof loc

/-- The chosen lift factors the unmodified point-set geometric coend by the actual counit. -/
abbrev chosenGeometricNativeChart : (DL) ⋙ G ≅ P := (facQ) ≪≫ (counit)

local notation "chart" => chosenGeometricNativeChart hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The checked point-set tensorator and unit descend along the actual chosen factorization. -/
@[instance_reducible]
def chosenGeometricRealizationMonoidal : (G).Monoidal := by
  letI := realizationMonoidal.{v}
  letI := toCGWH_pointProductMonoidal.{u, v}
  letI : Localization.Lifting (DL) diagramWeak P G := ⟨chart⟩
  exact Localization.Monoidal.functorMonoidalOfComp (DL) diagramWeak G P

local notation "hGM" => chosenGeometricRealizationMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The actual native chart is monoidal for the checked chosen lift. -/
theorem chosenGeometricNativeChart_isMonoidal :
    letI := realizationMonoidal.{v}
    letI := toCGWH_pointProductMonoidal.{u, v}
    letI := hGM
    (chart).hom.IsMonoidal := by
  let _ := realizationMonoidal.{v}
  let _ := toCGWH_pointProductMonoidal.{u, v}
  let _ : Localization.Lifting (DL) diagramWeak P G := ⟨chart⟩
  exact Localization.Monoidal.lifting_isMonoidal (DL) diagramWeak G P

end SSet.DerivedNativeRealizationTensor
