/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationNaturality
public import Mathlib.CategoryTheory.Localization.Prod

/-!
# Localization of the native two-input realization comparison

The given scalar pushout-product laws imply that tensoring by a cofibrant simplicial set
preserves weak maps between cofibrant coefficients. The two composites use the actual
chosen Reedy replacements and realized counit. They invert the product of the two
pointwise weak classes after coefficient localization, so the specified natural
isomorphism descends to a product of diagram localizations.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory BraidedCategory
open HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar)
open scoped CategoryTheory.Prod

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "Dgm" => SimplicialObject SSet

/-- Reedy weak equivalences are the coefficient weak equivalences in each external degree. -/
abbrev diagramWeak : MorphismProperty (SimplicialObject SSet.{w}) :=
  (weakEquivalences SSet.{w}).functorCategory SimplexCategoryᵒᵖ

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include cof_cof cof_triv hcof in
/-- The fixed-factor tensor adjunction is Quillen by specializing the scalar pushout-products
at the original initial map into the cofibrant factor. -/
theorem scalarTensor_isQuillen (K : SSet.{w}) (hK : IsCofibrant K) :
    (tc.adj K).IsQuillenAdjunction := by
  have hk : Mono (initial.to K) := by
    have h := (cofibration_iff _).mp hK
    rwa [hcof] at h
  have hleft {A B : SSet.{w}} (i : A ⟶ B) :
      IsIso (Functor.PushoutObjObj.ofHasPushout scalar (initial.to K) i).inl := by
    let e (X : SSet.{w}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      ((tc.adj X).ofNatIsoLeft (tensorLeftIsoTensorRight X)).leftAdjoint_preservesColimits
    let _ := e A
    let _ := e B
    have hA : IsInitial ((scalar.obj (⊥_ SSet.{w})).obj A) :=
      initialIsInitial.isInitialObj (tensorRight A) _
    have hB : IsInitial ((scalar.obj (⊥_ SSet.{w})).obj B) :=
      initialIsInitial.isInitialObj (tensorRight B) _
    let _ : IsIso ((scalar.obj (⊥_ SSet.{w})).map i) := isIso_of_isInitial hA hB _
    exact (Functor.PushoutObjObj.ofHasPushout scalar (initial.to K) i).isPushout.isIso_inl_of_isIso
  constructor
  · intro A B i hi
    let s := Functor.PushoutObjObj.ofHasPushout scalar (initial.to K) i
    let _ : IsIso s.inl := hleft i
    change cofibrations SSet.{w} ((scalar.obj K).map i)
    rw [← s.inl_ι]
    exact (cofibrations SSet.{w}).comp_mem _ _ ((cofibrations SSet.{w}).of_isIso s.inl)
      (cof_cof (initial.to K) i hk hi)
  · intro A B i hi
    let s := Functor.PushoutObjObj.ofHasPushout scalar (initial.to K) i
    let _ : IsIso s.inl := hleft i
    change trivialCofibrations SSet.{w} ((scalar.obj K).map i)
    rw [← s.inl_ι]
    exact (trivialCofibrations SSet.{w}).comp_mem _ _
      ((trivialCofibrations SSet.{w}).of_isIso s.inl) (cof_triv (initial.to K) i hk hi)

include tc cof_cof cof_triv hcof in
/-- The tensor of two weak maps between cofibrant native coefficients is weak. -/
theorem tensor_mem_weakEquivalences {A B K M : SSet.{w}} (f : A ⟶ B) (g : K ⟶ M)
    (hf : weakEquivalences SSet.{w} f) (hg : weakEquivalences SSet.{w} g)
    (hA : IsCofibrant A) (hB : IsCofibrant B) (hK : IsCofibrant K) (hM : IsCofibrant M) :
    weakEquivalences SSet.{w} (f ⊗ₘ g) := by
  have hleft (P : SSet.{w}) (hP : IsCofibrant P) {X Y : SSet.{w}} (a : X ⟶ Y)
      (ha : weakEquivalences SSet.{w} a) (hX : IsCofibrant X) (hY : IsCofibrant Y) :
      weakEquivalences SSet.{w} (P ◁ a) := by
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    let _ : WeakEquivalence a := (weakEquivalence_iff _).2 ha
    let _ : (tc.adj P).IsQuillenAdjunction := scalarTensor_isQuillen tc cof_cof cof_triv hcof P hP
    exact (weakEquivalence_iff _).1
      (Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := tc.adj P) a)
  have hright : weakEquivalences SSet.{w} (f ▷ K) := by
    let b := tensorLeftIsoTensorRight K
    exact ((weakEquivalences SSet.{w}).arrow_mk_iso_iff
      (Arrow.isoMk (b.app A) (b.app B) (b.hom.naturality f).symm)).mp (hleft K hK f hf hA hB)
  rw [tensorHom_def]
  exact (weakEquivalences SSet.{w}).comp_mem _ _ hright (hleft B hB g hg hK hM)

include tc sk cof_cof cof_triv in
/-- Realization of the chosen replacement preserves the original pointwise weak maps. -/
theorem realizedQ_mem_weakEquivalences {X Y : SimplicialObject SSet.{w}} (f : X ⟶ Y)
    (hf : diagramWeak f) : weakEquivalences SSet.{w} (realization.map ((Q).map f)) := by
  let _ := ReedyModel.generatedModelCategory R d
  have hq : weakEquivalences (SimplicialObject SSet.{w}) ((Q).map f) :=
    (replacement d).q_map_weak f hf
  exact (weakEquivalence_iff _).1 (CotensorResolution.realization_map_weak d tc sk
    (fun {_ _} k {_ _} i hk hi => cof_cof k i hk hi)
    (fun {_ _} k {_ _} i hk hi => cof_triv k i hk hi)
    ((Q).map f) hq ((replacement d).q_cofibrant X) ((replacement d).q_cofibrant Y))

variable {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- The literal source of the comparison: tensor the two chosen replacements, replace again,
realize, and localize. -/
def sourceComposite : (SimplicialObject SSet.{w} × SimplicialObject SSet.{w}) ⥤ H :=
  (Q).prod (Q) ⋙ tensor _ ⋙ (Q) ⋙ realization ⋙ loc

/-- Separately realize the original chosen replacements, then tensor and localize. -/
def targetComposite : (SimplicialObject SSet.{w} × SimplicialObject SSet.{w}) ⥤ H :=
  ((Q) ⋙ realization).prod ((Q) ⋙ realization) ⋙ tensor _ ⋙ loc

/-- The original two-map naturality gives a natural isomorphism on original diagram pairs. -/
def originalPairIso : sourceComposite d loc ≅ targetComposite d loc :=
  NatIso.ofComponents (fun X => localizedComparison d tc sk cof_cof cof_triv hcof loc X.1 X.2)
    (fun f => localizedComparison_naturality d tc sk cof_cof cof_triv hcof loc f.1 f.2)

include tc sk cof_cof cof_triv hcof in
/-- The target composite inverts each pair of pointwise weak equivalences. -/
theorem targetComposite_inverts : (diagramWeak.prod diagramWeak).IsInvertedBy
    (targetComposite d loc) := by
  intro X Y f hf
  change IsIso (loc.map (realization.map ((Q).map f.1) ⊗ₘ realization.map ((Q).map f.2)))
  apply Localization.inverts loc (weakEquivalences SSet.{w})
  exact tensor_mem_weakEquivalences tc cof_cof cof_triv hcof _ _
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f.1 hf.1)
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f.2 hf.2)
    (realized_replacement_cofibrant d tc sk cof_cof cof_triv X.1)
    (realized_replacement_cofibrant d tc sk cof_cof cof_triv Y.1)
    (realized_replacement_cofibrant d tc sk cof_cof cof_triv X.2)
    (realized_replacement_cofibrant d tc sk cof_cof cof_triv Y.2)

include tc sk cof_cof cof_triv hcof in
/-- The literal source inverts the same pairs by the specified natural isomorphism. -/
theorem sourceComposite_inverts : (diagramWeak.prod diagramWeak).IsInvertedBy
    (sourceComposite d loc) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (originalPairIso d tc sk cof_cof cof_triv hcof loc)).2
      (targetComposite_inverts d tc sk cof_cof cof_triv hcof loc)

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

/-- The literal source, descended to the product of the chosen diagram localization. -/
abbrev sourceLift : D × D ⥤ H :=
  Localization.lift (sourceComposite d loc)
    (sourceComposite_inverts d tc sk cof_cof cof_triv hcof loc) (dl.prod dl)

/-- The literal target, descended to the product of the chosen diagram localization. -/
abbrev targetLift : D × D ⥤ H :=
  Localization.lift (targetComposite d loc)
    (targetComposite_inverts d tc sk cof_cof cof_triv hcof loc) (dl.prod dl)

/-- The chosen-Q comparison descends to a natural isomorphism of these two specific lifts. -/
def descendedComparison : sourceLift d tc sk cof_cof cof_triv hcof loc dl ≅
    targetLift d tc sk cof_cof cof_triv hcof loc dl :=
  Localization.liftNatIso (dl.prod dl) (diagramWeak.prod diagramWeak) _ _
    (sourceLift d tc sk cof_cof cof_triv hcof loc dl)
    (targetLift d tc sk cof_cof cof_triv hcof loc dl)
    (originalPairIso d tc sk cof_cof cof_triv hcof loc)

/-- On original diagram pairs the descended map is the exact chosen comparison with the two
localization factorization maps. -/
theorem descendedComparison_hom_app (X Y : SimplicialObject SSet.{w}) :
    (descendedComparison d tc sk cof_cof cof_triv hcof loc dl).hom.app (dl.obj X, dl.obj Y) =
      (Localization.fac (sourceComposite d loc)
        (sourceComposite_inverts d tc sk cof_cof cof_triv hcof loc) (dl.prod dl)).hom.app (X, Y) ≫
      (localizedComparison d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
        (Localization.fac (targetComposite d loc)
          (targetComposite_inverts d tc sk cof_cof cof_triv hcof loc)
          (dl.prod dl)).inv.app (X, Y) :=
  Localization.liftNatTrans_app (dl.prod dl) (diagramWeak.prod diagramWeak) _ _ _ _
    (originalPairIso d tc sk cof_cof cof_triv hcof loc).hom (X, Y)

end SSet.DerivedNativeRealizationTensor
