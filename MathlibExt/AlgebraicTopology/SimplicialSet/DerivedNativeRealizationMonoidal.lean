/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Native chosen realization on the localized tensors

Descend the checked monoidal structure of the actual coend using the original generated
replacement counit in the factorization chart. The chosen functor is the lift of
`Q ⋙ realization ⋙ loc`, not a different representative for a total derived tensor.
The tensor chart compares its
forward map with the earlier descended comparison, using the original counits.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uD vD uH vH

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor (LaxMonoidal OplaxMonoidal)
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso ordinaryUnitIso realizationMonoidal)

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include tc cof_cof cof_triv hcof in
/-- The original weak equivalences in the coefficient category localize its native tensor. -/
theorem coefficientWeak_isMonoidal : (weakEquivalences SSet.{w}).IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' _ fun f g hf hg =>
    tensor_mem_weakEquivalences tc cof_cof cof_triv hcof f g hf hg
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

variable [((weakEquivalences SSet.{w})).IsMonoidal]
  {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- The localized native coefficient tensor, with the image of the ordinary unit. -/
abbrev LocalizedCoefficientTensor :=
  LocalizedMonoidal loc (weakEquivalences SSet.{w}) (Iso.refl (loc.obj (𝟙_ SSet.{w})))

/-- The same original coefficient localization with its localized tensor. -/
abbrev coefficientLocalization : SSet.{w} ⥤ LocalizedCoefficientTensor loc :=
  Localization.Monoidal.toMonoidalCategory loc _ (Iso.refl (loc.obj (𝟙_ SSet.{w})))

local notation "CL" => coefficientLocalization loc

/-- The native coefficient tensor factorization on original objects. -/
abbrev coefficientTensorChart (A B : SSet.{w}) :
    (CL).obj A ⊗ (CL).obj B ≅ (CL).obj (A ⊗ B) :=
  Localization.Monoidal.μ loc _ (Iso.refl (loc.obj (𝟙_ SSet.{w}))) A B

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)
  {V : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

include tc sk cof_cof cof_triv in
/-- Weak inversion for the coend after the literal generated replacement. -/
theorem chosenRealization_inverts : diagramWeak.IsInvertedBy ((Q) ⋙ realization ⋙ (CL)) :=
  fun _ _ f hf => Localization.inverts (CL) (weakEquivalences SSet.{w}) _
    (realizedQ_mem_weakEquivalences d tc sk cof_cof cof_triv f hf)

/-- The actual generated counit, realized and localized, is a natural isomorphism. -/
def originalRealizedCounit : (Q) ⋙ realization ⋙ (CL) ≅ realization ⋙ (CL) :=
  NatIso.ofComponents (fun X =>
    Localization.isoOfHom (CL) (weakEquivalences SSet.{w}) (realization.map ((q).app X))
      ((weakEquivalence_iff _).mp (realization_counit_weak d tc sk cof_cof cof_triv hcof X)))
    (fun f => NatTrans.naturality (Functor.whiskerRight (q) (realization ⋙ (CL))) f)

variable [(diagramWeak.{w}).IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "DL" => tensorLocalization dl
local notation "hQ" => chosenRealization_inverts tc cof_cof cof_triv loc d sk

/-- The lift of the coend on the original chosen replacements. -/
abbrev chosenRealizationLift : LocalizedDiagramTensor dl ⥤ LocalizedCoefficientTensor loc :=
  Localization.lift ((Q) ⋙ realization ⋙ (CL)) hQ (DL)

local notation "G" => chosenRealizationLift tc cof_cof cof_triv loc d sk dl

/-- The canonical chart for the lift of the chosen coend, before applying its counit. -/
abbrev chosenRealizationFac : (DL) ⋙ G ≅ (Q) ⋙ realization ⋙ (CL) :=
  Localization.fac ((Q) ⋙ realization ⋙ (CL)) hQ (DL)

local notation "facQ" => chosenRealizationFac tc cof_cof cof_triv loc d sk dl

/-- The same lift also factors the unreplaced coend through the actual generated counit. -/
abbrev chosenNativeChart : (DL) ⋙ G ≅ realization ⋙ (CL) :=
  (facQ) ≪≫ originalRealizedCounit tc cof_cof cof_triv hcof loc d sk

local notation "chart" => chosenNativeChart tc cof_cof cof_triv hcof loc d sk dl

/-- Descend the already checked monoidal structure of the actual coend, using the precise
factorization chart consisting of the chosen lift's factorization and the generated counit. -/
@[instance_reducible]
def chosenRealizationLiftMonoidal : (G).Monoidal := by
  letI := realizationMonoidal.{w}
  letI : Localization.Lifting (DL) diagramWeak (realization ⋙ (CL)) G := ⟨chart⟩
  exact Localization.Monoidal.functorMonoidalOfComp (DL) diagramWeak G (realization ⋙ (CL))

local notation "hGM" => chosenRealizationLiftMonoidal tc cof_cof cof_triv hcof loc d sk dl

private theorem chosenNativeChart_isMonoidal :
    letI := realizationMonoidal.{w}
    letI := hGM
    (chart).hom.IsMonoidal := by
  let _ := realizationMonoidal.{w}
  let _ : Localization.Lifting (DL) diagramWeak (realization ⋙ (CL)) G := ⟨chart⟩
  exact Localization.Monoidal.lifting_isMonoidal (DL) diagramWeak G (realization ⋙ (CL))

omit [ModelCategory SSet.{w}] [(weakEquivalences SSet.{w}).IsMonoidal]
  [diagramWeak.{w}.IsMonoidal] in
private theorem oplaxTensor_naturality {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] {J K : C ⥤ E} [J.Monoidal] [K.Monoidal]
    (a : J ⟶ K) [a.IsMonoidal] (X Y : C) :
    δ J X Y ≫ (a.app X ⊗ₘ a.app Y) = a.app (X ⊗ Y) ≫ δ K X Y := by
  apply (cancel_epi (LaxMonoidal.μ J X Y)).mp
  apply (cancel_mono (LaxMonoidal.μ K X Y)).mp
  simpa only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ,
    Category.comp_id] using (NatTrans.IsMonoidal.tensor (τ := a) X Y).symm

omit [ModelCategory SSet.{w}] [(weakEquivalences SSet.{w}).IsMonoidal]
  [diagramWeak.{w}.IsMonoidal] in
private theorem oplaxUnit_naturality {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] {J K : C ⥤ E} [J.Monoidal] [K.Monoidal]
    (a : J ⟶ K) [a.IsMonoidal] : η J = a.app (𝟙_ C) ≫ η K := by
  apply (cancel_epi (LaxMonoidal.ε J)).mp
  simp only [NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]

local notation "c" => SSet.RealizationDiagonalGenerators.comparison
local notation "μd" => diagramTensorChart dl
local notation "μc" => coefficientTensorChart loc

/-- The global cotensorator, read in the unreplaced charts, is the original forward coend map. -/
theorem chosenRealization_native_chart (X Y : SimplicialObject SSet.{w}) :
    letI := hGM
    (G).map (μd X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y) ≫
        ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫
        (μc (realization.obj X) (realization.obj Y)).hom =
      (chart).hom.app (X ⊗ Y) ≫ (CL).map (c X Y) := by
  let _ := realizationMonoidal.{w}
  let _ := hGM
  let _ := chosenNativeChart_isMonoidal tc cof_cof cof_triv hcof loc d sk dl
  have h := oplaxTensor_naturality (chart).hom X Y
  change ((G).map (μd X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y)) ≫
    ((chart).hom.app X ⊗ₘ (chart).hom.app Y) =
      (chart).hom.app (X ⊗ Y) ≫ (CL).map (c X Y) ≫
        (μc (realization.obj X) (realization.obj Y)).inv at h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun k => k ≫ (μc (realization.obj X) (realization.obj Y)).hom) h

/-- The global unit map is the realized actual replacement counit of the constant zero simplex,
followed by the original zero-simplex unit comparison. -/
theorem chosenRealization_unit_chart :
    letI := hGM
    η G = (facQ).hom.app unitDiagram.{w} ≫ (CL).map (chosenUnitMap d) := by
  let _ := realizationMonoidal.{w}
  let _ := hGM
  let _ := chosenNativeChart_isMonoidal tc cof_cof cof_triv hcof loc d sk dl
  have h := oplaxUnit_naturality (chart).hom
  let j := diagramUnitIso.{w}.hom
  change (G).map ((DL).map j) ≫ η G =
    (chart).hom.app (𝟙_ _) ≫ (CL).map (realization.map j ≫ realizationUnitIso.{w}.hom) ≫ 𝟙 _ at h
  have hn := (chart).hom.naturality j
  change (G).map ((DL).map j) ≫ (chart).hom.app unitDiagram.{w} =
    (chart).hom.app (𝟙_ _) ≫ (CL).map (realization.map j) at hn
  apply (cancel_epi ((G).map ((DL).map j))).mp
  calc
    _ = (chart).hom.app (𝟙_ _) ≫
        (CL).map (realization.map j ≫ realizationUnitIso.{w}.hom) := by
      rw [h, Category.comp_id]
    _ = (G).map ((DL).map j) ≫ (chart).hom.app unitDiagram.{w} ≫
        (CL).map realizationUnitIso.{w}.hom := by
      rw [(CL).map_comp, ← Category.assoc, ← hn, Category.assoc]
    _ = _ := by
      change _ ≫ ((facQ).hom.app unitDiagram.{w} ≫
        (CL).map (realization.map ((q).app unitDiagram.{w}))) ≫
        (CL).map realizationUnitIso.{w}.hom = _
      rw [chosenUnitMap, (CL).map_comp, Category.assoc]

omit [diagramWeak.{w}.IsMonoidal] in
private theorem coefficientTensorChart_map {A A' B B' : SSet.{w}} (f : A ⟶ A') (g : B ⟶ B') :
    (μc A B).hom ≫ (CL).map (f ⊗ₘ g) =
      ((CL).map f ⊗ₘ (CL).map g) ≫ (μc A' B').hom := by
  have h := Functor.Monoidal.map_tensor (CL) f g
  change (CL).map (f ⊗ₘ g) =
    (μc A B).inv ≫ ((CL).map f ⊗ₘ (CL).map g) ≫ (μc A' B').hom at h
  rw [h, Iso.hom_inv_id_assoc]

/-- The old binary source is compared to realization of the original tensor by the actual
outer counit followed by the tensor of the two actual input counits. -/
def binarySourceCounitIso (X Y : SimplicialObject SSet.{w}) :
    (CL).obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj Y))) ≅
      (CL).obj (realization.obj (X ⊗ Y)) :=
  Localization.isoOfHom (CL) (weakEquivalences SSet.{w})
    (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y))) (by
      apply (weakEquivalence_iff _).mp
      rw [realization.map_comp]
      let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof ((Q).obj X ⊗ (Q).obj Y)
      let _ := realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
        ((q).app X) ((q).app Y) (counit_diagramWeak d X) (counit_diagramWeak d Y)
      infer_instance)

/-- In the chosen charts the global cotensorator is the exact original descended comparison,
with the actual source counits bridging the two chosen tensor representatives. -/
theorem chosenRealization_tensor_chart (X Y : SimplicialObject SSet.{w}) :
    letI := hGM
    (G).map (μd X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y) ≫
        ((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫
        (μc (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom =
      (facQ).hom.app (X ⊗ Y) ≫ (CL).map (realization.map ((q).app (X ⊗ Y))) ≫
        (binarySourceCounitIso tc cof_cof cof_triv hcof loc d sk X Y).inv ≫
        onOriginal d tc sk cof_cof cof_triv hcof (CL) (DL) X Y := by
  let _ := hGM
  let post := (CL).map (realization.map ((q).app X) ⊗ₘ realization.map ((q).app Y))
  have hw (T : SimplicialObject SSet.{w}) :
      weakEquivalences SSet.{w} (realization.map ((q).app T)) :=
    (weakEquivalence_iff _).mp (realization_counit_weak d tc sk cof_cof cof_triv hcof T)
  let _ : IsIso post := Localization.inverts (CL) (weakEquivalences SSet.{w}) _
    (MorphismProperty.tensorHom_mem _ _ _ (hw X) (hw Y))
  let pre := (G).map (μd X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y)
  let pair := (facQ).hom.app X ⊗ₘ (facQ).hom.app Y
  let coeff := (μc (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom
  let bridge := binarySourceCounitIso tc cof_cof cof_triv hcof loc d sk X Y
  let a := onOriginal d tc sk cof_cof cof_triv hcof (CL) (DL) X Y
  let b := (facQ).hom.app (X ⊗ Y) ≫ (CL).map (realization.map ((q).app (X ⊗ Y)))
  have hb : (chart).hom.app (X ⊗ Y) = b := rfl
  have ht : pair ≫ coeff ≫ post = ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫
      (μc (realization.obj X) (realization.obj Y)).hom := by
    change _ = (((facQ).hom.app X ≫ (CL).map (realization.map ((q).app X))) ⊗ₘ
      ((facQ).hom.app Y ≫ (CL).map (realization.map ((q).app Y)))) ≫ _
    rw [← tensorHom_comp_tensorHom_assoc]
    exact congrArg (fun k => pair ≫ k) (coefficientTensorChart_map loc
      (realization.map ((q).app X)) (realization.map ((q).app Y)))
  have hs : a ≫ post = bridge.hom ≫ (CL).map (c X Y) :=
    descendedComparison_counit_square d tc sk cof_cof cof_triv hcof (DL) (CL) X Y
  apply (cancel_mono post).mp
  calc
    _ = pre ≫ pair ≫ coeff ≫ post := by
      simp only [pre, Category.assoc]
      rfl
    _ = pre ≫ ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫
        (μc (realization.obj X) (realization.obj Y)).hom := congrArg (fun k => pre ≫ k) ht
    _ = b ≫ (CL).map (c X Y) := by
      rw [← hb]
      simpa only [pre, Category.assoc] using
        chosenRealization_native_chart tc cof_cof cof_triv hcof loc d sk dl X Y
    _ = (b ≫ bridge.inv ≫ a) ≫ post := by
      simp only [Category.assoc, hs, Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [b, Category.assoc]
      rfl

/-- The forward comparison obeys associativity on arbitrary localized objects. -/
theorem chosenRealization_associativity (A B C : LocalizedDiagramTensor dl) :
    letI := hGM
    δ G (A ⊗ B) C ≫ (δ G A B ▷ (G).obj C) ≫ (α_ ((G).obj A) ((G).obj B) ((G).obj C)).hom =
      (G).map (α_ A B C).hom ≫ δ G A (B ⊗ C) ≫ ((G).obj A ◁ δ G B C) := by
  let _ := hGM
  exact OplaxMonoidal.associativity G A B C

/-- Both original unit orientations extend to all objects of the diagram localization. -/
theorem chosenRealization_unitors (A : LocalizedDiagramTensor dl) :
    letI := hGM
    (δ G (𝟙_ _) A ≫ (η G ▷ (G).obj A) ≫ (λ_ ((G).obj A)).hom = (G).map (λ_ A).hom) ∧
      (δ G A (𝟙_ _) ≫ ((G).obj A ◁ η G) ≫ (ρ_ ((G).obj A)).hom = (G).map (ρ_ A).hom) := by
  let _ := hGM
  exact ⟨OplaxMonoidal.left_unitality_hom G A, OplaxMonoidal.right_unitality_hom G A⟩

end SSet.DerivedNativeRealizationTensor
