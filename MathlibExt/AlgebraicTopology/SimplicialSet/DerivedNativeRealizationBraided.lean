/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationBraided
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationMonoidal

/-!
# Braiding of the native chosen realization lift

The native tensor charts identify the forward cotensorator on the original diagrams. They
relate its braiding identity to the actual point-set coend identity. Naturality transports
the resulting equation to arbitrary localized objects. The braided structure keeps the
existing monoidal structure, including its unit and the actual chosen replacement charts.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uD vD uH vH

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open CategoryTheory.Functor (LaxMonoidal OplaxMonoidal)
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram)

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
  [(weakEquivalences SSet.{w}).IsMonoidal]
  {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)
  {V : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  [diagramWeak.{w}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "CL" => coefficientLocalization loc
local notation "DL" => tensorLocalization dl
local notation "G" => chosenRealizationLift tc cof_cof cof_triv loc d sk dl
local notation "hGM" => chosenRealizationLiftMonoidal tc cof_cof cof_triv hcof loc d sk dl
local notation "chart" => chosenNativeChart tc cof_cof cof_triv hcof loc d sk dl
local notation "μd" => diagramTensorChart dl
local notation "μc" => coefficientTensorChart loc
local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- The braiding law at original pairs, through the exact native tensor and replacement charts. -/
theorem chosenRealization_braiding_onOriginal (X Y : SimplicialObject SSet.{w}) :
    letI := hGM
    let A := (DL).obj X
    let B := (DL).obj Y
    δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom =
      (G).map (β_ A B).hom ≫ δ G B A := by
  let _ := hGM
  let A := (DL).obj X
  let B := (DL).obj Y
  let RX := realization.obj X
  let RY := realization.obj Y
  let pre := (G).map (μd X Y).inv
  let post := ((chart).app Y ⊗ᵢ (chart).app X) ≪≫ μc RY RX
  let tXY := (chart).hom.app X ⊗ₘ (chart).hom.app Y
  let tYX := (chart).hom.app Y ⊗ₘ (chart).hom.app X
  let bD := (β_ X Y).hom
  let bC := (β_ RX RY).hom
  have hd : (μd X Y).inv ≫ (β_ A B).hom = (DL).map bD ≫ (μd Y X).inv := by
    rw [localized_diagram_braiding dl X Y, Iso.inv_hom_id_assoc]
  have hdmap : pre ≫ (G).map (β_ A B).hom = (G).map ((DL).map bD) ≫ (G).map (μd Y X).inv := by
    simpa only [Functor.map_comp] using congrArg (fun k => (G).map k) hd
  have hc : (β_ ((CL).obj RX) ((CL).obj RY)).hom ≫ (μc RY RX).hom =
      (μc RX RY).hom ≫ (CL).map bC :=
    (Functor.Braided.braided (F := (CL)) RX RY).symm
  have hn : tXY ≫ (β_ ((CL).obj RX) ((CL).obj RY)).hom =
      (β_ ((G).obj A) ((G).obj B)).hom ≫ tYX :=
    braiding_naturality ((chart).hom.app X) ((chart).hom.app Y)
  have hchart : (G).map ((DL).map bD) ≫ (chart).hom.app (Y ⊗ X) =
      (chart).hom.app (X ⊗ Y) ≫ (CL).map (realization.map bD) :=
    (chart).hom.naturality bD
  change δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom = _
  apply (cancel_epi pre).mp
  apply (cancel_mono post.hom).mp
  calc
    _ = pre ≫ δ G A B ≫ tXY ≫ (β_ ((CL).obj RX) ((CL).obj RY)).hom ≫ (μc RY RX).hom := by
      change (pre ≫ (δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom)) ≫
        (tYX ≫ (μc RY RX).hom) = _
      simpa only [Category.assoc] using congrArg
        (fun k => pre ≫ δ G A B ≫ k ≫ (μc RY RX).hom) hn.symm
    _ = pre ≫ δ G A B ≫ tXY ≫ (μc RX RY).hom ≫ (CL).map bC :=
      congrArg (fun k => pre ≫ δ G A B ≫ tXY ≫ k) hc
    _ = (chart).hom.app (X ⊗ Y) ≫ (CL).map (c X Y) ≫ (CL).map bC := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫ (CL).map bC)
        (chosenRealization_native_chart tc cof_cof cof_triv hcof loc d sk dl X Y)
    _ = (chart).hom.app (X ⊗ Y) ≫ (CL).map (realization.map bD) ≫ (CL).map (c Y X) := by
      simpa only [Functor.map_comp] using congrArg (fun k => (chart).hom.app (X ⊗ Y) ≫ (CL).map k)
        (SSet.RealizationDiagonalGenerators.comparison_braiding X Y)
    _ = (G).map ((DL).map bD) ≫ (chart).hom.app (Y ⊗ X) ≫ (CL).map (c Y X) := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫ (CL).map (c Y X)) hchart.symm
    _ = (G).map ((DL).map bD) ≫ (G).map (μd Y X).inv ≫ δ G B A ≫ tYX ≫ (μc RY RX).hom :=
      congrArg (fun k => (G).map ((DL).map bD) ≫ k)
        (chosenRealization_native_chart tc cof_cof cof_triv hcof loc d sk dl Y X).symm
    _ = _ := by
      change _ = (pre ≫ ((G).map (β_ A B).hom ≫ δ G B A)) ≫ (tYX ≫ (μc RY RX).hom)
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ δ G B A ≫ tYX ≫ (μc RY RX).hom) hdmap.symm

/-- The actual forward cotensorator preserves the braiding at arbitrary localized objects. -/
theorem chosenRealization_braiding (A B : LocalizedDiagramTensor dl) :
    letI := hGM
    δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom =
      (G).map (β_ A B).hom ≫ δ G B A := by
  let _ := hGM
  let _ := Localization.essSurj (DL) diagramWeak
  let X := (DL).objPreimage A
  let Y := (DL).objPreimage B
  let f := ((DL).objObjPreimageIso A).hom
  let g := ((DL).objObjPreimageIso B).hom
  let p := (G).map (f ⊗ₘ g)
  have h := chosenRealization_braiding_onOriginal tc cof_cof cof_triv hcof loc d sk dl X Y
  dsimp only at h
  apply (cancel_epi p).mp
  calc
    _ = δ G ((DL).obj X) ((DL).obj Y) ≫ ((G).map f ⊗ₘ (G).map g) ≫
        (β_ ((G).obj A) ((G).obj B)).hom := by
      simpa only [p, Category.assoc] using congrArg
        (fun k => k ≫ (β_ ((G).obj A) ((G).obj B)).hom) (OplaxMonoidal.δ_natural G f g).symm
    _ = δ G ((DL).obj X) ((DL).obj Y) ≫ (β_ ((G).obj ((DL).obj X)) ((G).obj ((DL).obj Y))).hom ≫
        ((G).map g ⊗ₘ (G).map f) :=
      congrArg (fun k => δ G ((DL).obj X) ((DL).obj Y) ≫ k)
        (braiding_naturality ((G).map f) ((G).map g))
    _ = (G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫ δ G ((DL).obj Y) ((DL).obj X) ≫
        ((G).map g ⊗ₘ (G).map f) := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫ ((G).map g ⊗ₘ (G).map f)) h
    _ = (G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫ (G).map (g ⊗ₘ f) ≫ δ G B A :=
      congrArg (fun k => (G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫ k)
        (OplaxMonoidal.δ_natural G g f)
    _ = _ := by
      have hf := congrArg (fun k => (G).map k) (braiding_naturality f g).symm
      simpa only [p, Functor.map_comp, Category.assoc] using congrArg (fun k => k ≫ δ G B A) hf

/-- The inverse tensorator of the same monoidal structure satisfies the lax-oriented law. -/
theorem chosenRealization_lax_braiding (A B : LocalizedDiagramTensor dl) :
    letI := hGM
    LaxMonoidal.μ G A B ≫ (G).map (β_ A B).hom =
      (β_ ((G).obj A) ((G).obj B)).hom ≫ LaxMonoidal.μ G B A := by
  let _ := hGM
  apply (cancel_mono (δ G B A)).mp
  simpa only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id] using congrArg (fun k => LaxMonoidal.μ G A B ≫ k)
      (chosenRealization_braiding tc cof_cof cof_triv hcof loc d sk dl A B).symm

/-- Upgrade the specified chosen realization lift without changing any monoidal field. -/
@[instance_reducible]
def chosenRealizationLiftBraided : (G).Braided where
  toMonoidal := hGM
  braided := chosenRealization_lax_braiding tc cof_cof cof_triv hcof loc d sk dl

end SSet.DerivedNativeRealizationTensor
