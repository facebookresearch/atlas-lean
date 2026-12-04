/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorRealizationBrown
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.SimplicialObject.ReedyMonomorphisms
public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationDiagonalIso
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Realization of the tensor of chosen native Reedy replacements

With a model structure on simplicial sets whose cofibrations are monomorphisms, the actual
Reedy cofibrations of bisimplicial sets are monomorphisms. In particular the pointwise tensor
of the chosen cofibrant replacements is Reedy cofibrant. Realizing its own replacement
counit gives a weak map; composing with the native binary realization comparison gives the
comparison with the tensor of the realized replacements. Its image in the localization is
an isomorphism. This does not assert monoidality of a total derived functor or product
preservation for a different scalar weight.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure

/-- Restrict the chosen generated Reedy cofibration factorization to the initial maps. -/
def replacement :
    letI := ReedyModel.generatedModelCategory R d
    CofibrantReplacementData (C := SimplicialObject SSet.{w}) :=
  letI := ReedyModel.generatedModelCategory R d
  CofibrantReplacementData.ofFunctorialFactorization
    (ReedyModel.generatedCofibrantFactorizationData R d)

local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

include d in
/-- The generated Reedy cofibrations are the ordinary monomorphisms of bisimplicial sets. -/
theorem reedyCofibrations_eq_monomorphisms
    (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w}) :
    letI := ReedyModel.generatedModelCategory R d
    cofibrations (SimplicialObject SSet.{w}) = monomorphisms (SimplicialObject SSet.{w}) := by
  change ReedyStructure.latchingClass R (cofibrations SSet.{w}) = _
  rw [hcof, ← SimplicialObject.reedyLeft_eq_latchingClass,
    SimplicialObject.reedyLeft_monomorphisms_eq]

/-- Every native bisimplicial set is cofibrant when the coefficient cofibrations are monos. -/
theorem isReedyCofibrant (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})
    (X : SimplicialObject SSet.{w}) :
    letI := ReedyModel.generatedModelCategory R d
    IsCofibrant X := by
  let _ := ReedyModel.generatedModelCategory R d
  rw [isCofibrant_iff, cofibration_iff, reedyCofibrations_eq_monomorphisms d hcof]
  let _ : ∀ j, Mono ((initial.to X).app j) := fun j => by
    let _ : ∀ k, Mono (((initial.to X).app j).app k) := fun k => by
      let h := initialIsInitial.isInitialObj
        ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj j) (⊥_ (SimplicialObject SSet.{w}))
      let hk := h.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type w)).obj k) _
      have hEmpty : IsEmpty (((⊥_ (SimplicialObject SSet.{w})).obj j).obj k) :=
        (Types.initial_iff_empty _).mp ⟨hk⟩
      apply (mono_iff_injective _).2
      intro a
      exact (hEmpty.false a).elim
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The pointwise tensor of the actual replacements satisfies the original latching-corner test. -/
theorem tensor_replacements_latching_cofibration
    (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})
    (X Y : SimplicialObject SSet.{w}) (j : SimplexCategoryᵒᵖ) :
    cofibrations SSet.{w} (ReedyStructure.latchingCorner R
      (initial.to ((Q).obj X ⊗ (Q).obj Y)) j) := by
  exact (CotensorResolution.isReedyCofibrant_iff_latchingCorners d _).mp
    (isReedyCofibrant d hcof _) j

/-- The weak representative uses the actual generated counit, then the native comparison. -/
def comparison (X Y : SimplicialObject SSet.{w}) :
    realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj Y)) ⟶
      realization.obj ((Q).obj X) ⊗ realization.obj ((Q).obj Y) :=
  realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)) ≫
    RealizationDiagonalGenerators.comparison ((Q).obj X) ((Q).obj Y)

/-- With the same chosen counit, the point-set factor is the exact native isomorphism. -/
theorem comparison_eq (X Y : SimplicialObject SSet.{w}) :
    comparison d X Y = realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)) ≫
      (comparisonIso ((Q).obj X) ((Q).obj Y)).hom := by
  rw [comparison, comparison_eq_iso_hom]

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include tc sk cof_cof cof_triv hcof in
/-- Realization sends the actual extra replacement counit on the tensor to a weak equivalence. -/
theorem realization_counit_weak (X : SimplicialObject SSet.{w}) :
    WeakEquivalence (realization.map ((q).app X)) := by
  let _ := ReedyModel.generatedModelCategory R d
  have hw : ∀ j, weakEquivalences SSet.{w} (((q).app X).app j) :=
    ((replacement d).q_trivialFibration X).2
  exact CotensorResolution.realization_map_weak d tc sk
    (fun {_ _} k {_ _} i hk hi => cof_cof k i hk hi)
    (fun {_ _} k {_ _} i hk hi => cof_triv k i hk hi)
    ((q).app X) hw ((replacement d).q_cofibrant X) (isReedyCofibrant d hcof X)

include tc sk cof_cof cof_triv in
/-- Each realized replacement is cofibrant in the coefficient model. -/
theorem realized_replacement_cofibrant (X : SimplicialObject SSet.{w}) :
    IsCofibrant (realization.obj ((Q).obj X)) := by
  let _ := ReedyModel.generatedModelCategory R d
  let _ : (CotensorResolution.realizationAdjunction tc).IsQuillenAdjunction :=
    CotensorResolution.realizationAdjunction_isQuillen d tc sk
      (fun {_ _} k {_ _} i hk hi => cof_cof k i hk hi)
      (fun {_ _} k {_ _} i hk hi => cof_triv k i hk hi)
  exact Adjunction.IsQuillenAdjunction.preservesCofibrantObjects
    (adj := CotensorResolution.realizationAdjunction tc) ((replacement d).q_cofibrant X)

include tc sk cof_cof cof_triv hcof in
/-- The representative of the derived realization/tensor comparison is weak. -/
theorem comparison_weak (X Y : SimplicialObject SSet.{w}) :
    WeakEquivalence (comparison d X Y) := by
  rw [comparison_eq]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof ((Q).obj X ⊗ (Q).obj Y)
  infer_instance

/-- The weak representative gives the comparison isomorphism in the chosen localization. -/
def localizedComparison {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
    [loc.IsLocalization (weakEquivalences SSet.{w})] (X Y : SimplicialObject SSet.{w}) :
    loc.obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj Y))) ≅
      loc.obj (realization.obj ((Q).obj X) ⊗ realization.obj ((Q).obj Y)) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (comparison d X Y)
    ((weakEquivalence_iff _).mp (comparison_weak d tc sk cof_cof cof_triv hcof X Y))

/-- In the localization the actual forward map is the image of the chosen counit and comparison. -/
theorem localizedComparison_hom {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
    [loc.IsLocalization (weakEquivalences SSet.{w})] (X Y : SimplicialObject SSet.{w}) :
    (localizedComparison d tc sk cof_cof cof_triv hcof loc X Y).hom =
      loc.map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y))) ≫
        loc.map (comparisonIso ((Q).obj X) ((Q).obj Y)).hom := by
  change loc.map (comparison d X Y) = _
  rw [comparison_eq, Functor.map_comp]

end SSet.DerivedNativeRealizationTensor
