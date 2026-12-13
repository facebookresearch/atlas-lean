/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeDiagram
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Whiskering

/-!
# Reindexing full spectral-sequence diagrams

Precomposition of a supported spectral-object diagram by an arbitrary functor
retains its original spectral-sequence recipe and page bound. The resulting
full sequence diagram is canonically isomorphic to precomposition of the
original full sequence diagram.

The comparison commutes with transformations of both the original diagram and
the indexing functor. Identity and composition use the native unitors and
associators. Opposite and unop comparison commute with the same precomposition
through the native opposite-composition isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uI uP uJ₀ vJ₀ uJ₁ vJ₁ uJ₂ vJ₂

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {P : Type uP}
  {c : ℤ → ComplexShape P} {r₀ : ℤ}
  {J₀ : Type uJ₀} [Category.{vJ₀} J₀]
  {J₁ : Type uJ₁} [Category.{vJ₁} J₁]
  {J₂ : Type uJ₂} [Category.{vJ₂} J₂]

/-- Precomposition retains the original support at the image of each index. -/
local instance reindexedDiagram_support (data : SpectralSequenceDataCore I c r₀)
    (L : J₀ ⥤ J₁) (D : J₁ ⥤ SpectralObject C I)
    [∀ j, (D.obj j).HasSpectralSequence data] :
    ∀ j, ((L ⋙ D).obj j).HasSpectralSequence data :=
  fun j => by
    change (D.obj (L.obj j)).HasSpectralSequence data
    infer_instance

/-- Forming full spectral sequences commutes with arbitrary precomposition of
the indexing category, using the same original object and full map at each index. -/
def reindexSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (L : J₀ ⥤ J₁) (D : J₁ ⥤ SpectralObject C I)
    [∀ j, (D.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data (L ⋙ D) ≅ L ⋙ spectralSequenceDiagram data D :=
  NatIso.ofComponents (fun j => Iso.refl ((D.obj (L.obj j)).spectralSequence data))
    (by
      intro i j f
      change (D.map (L.map f)).spectralSequenceMap data ≫ 𝟙 _ =
        𝟙 _ ≫ (D.map (L.map f)).spectralSequenceMap data
      simp only [Category.comp_id, Category.id_comp])

/-- Every forward reindexing component is the identity of the original full
spectral sequence at the image index. -/
@[simp]
theorem reindexSpectralSequenceDiagramIso_hom_app
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁)
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] (j : J₀) :
    (reindexSpectralSequenceDiagramIso data L D).hom.app j =
      𝟙 ((D.obj (L.obj j)).spectralSequence data) := rfl

/-- Every inverse reindexing component is the same identity full morphism. -/
@[simp]
theorem reindexSpectralSequenceDiagramIso_inv_app
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁)
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] (j : J₀) :
    (reindexSpectralSequenceDiagramIso data L D).inv.app j =
      𝟙 ((D.obj (L.obj j)).spectralSequence data) := rfl

/-- Reindexing comparison commutes with an arbitrary transformation of the
original supported diagrams, through native left whiskering. -/
@[reassoc]
theorem reindexSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁)
    {D E : J₁ ⥤ SpectralObject C I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data] (α : D ⟶ E) :
    spectralSequenceDiagramMap data (Functor.whiskerLeft L α) ≫
        (reindexSpectralSequenceDiagramIso data L E).hom =
      (reindexSpectralSequenceDiagramIso data L D).hom ≫
        Functor.whiskerLeft L (spectralSequenceDiagramMap data α) := by
  apply NatTrans.ext
  funext j
  change (α.app (L.obj j)).spectralSequenceMap data ≫ 𝟙 _ =
    𝟙 _ ≫ (α.app (L.obj j)).spectralSequenceMap data
  simp only [Category.comp_id, Category.id_comp]

/-- A transformation of indexing functors gives the same full maps before
and after reindexing comparison. No invertibility of that transformation is required. -/
@[reassoc]
theorem reindexSpectralSequenceDiagramIso_index_naturality
    (data : SpectralSequenceDataCore I c r₀) {L M : J₀ ⥤ J₁}
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] (θ : L ⟶ M) :
    spectralSequenceDiagramMap data (Functor.whiskerRight θ D) ≫
        (reindexSpectralSequenceDiagramIso data M D).hom =
      (reindexSpectralSequenceDiagramIso data L D).hom ≫
        Functor.whiskerRight θ (spectralSequenceDiagram data D) := by
  apply NatTrans.ext
  funext j
  change (D.map (θ.app j)).spectralSequenceMap data ≫ 𝟙 _ =
    𝟙 _ ≫ (D.map (θ.app j)).spectralSequenceMap data
  simp only [Category.comp_id, Category.id_comp]

/-- Reindexing by the identity functor agrees with the original diagram map
of the native left unitor and the left unitor of its full sequence diagram. -/
@[reassoc]
theorem reindexSpectralSequenceDiagramIso_id
    (data : SpectralSequenceDataCore I c r₀)
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    (reindexSpectralSequenceDiagramIso data (𝟭 J₁) D).hom ≫
        (Functor.leftUnitor (spectralSequenceDiagram data D)).hom =
      spectralSequenceDiagramMap data (Functor.leftUnitor D).hom := by
  apply NatTrans.ext
  funext j
  change 𝟙 ((D.obj j).spectralSequence data) ≫ 𝟙 _ =
    (𝟙 (D.obj j)).spectralSequenceMap data
  simp only [Hom.spectralSequenceMap_id, Category.id_comp]

/-- Iterated reindexing agrees with composite reindexing through the native
associators of the original and full sequence diagrams. -/
@[reassoc]
theorem reindexSpectralSequenceDiagramIso_comp
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁) (M : J₁ ⥤ J₂)
    (D : J₂ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    (spectralSequenceDiagramMap data (Functor.associator L M D).hom ≫
        (reindexSpectralSequenceDiagramIso data L (M ⋙ D)).hom) ≫
          Functor.whiskerLeft L (reindexSpectralSequenceDiagramIso data M D).hom =
      (reindexSpectralSequenceDiagramIso data (L ⋙ M) D).hom ≫
        (Functor.associator L M (spectralSequenceDiagram data D)).hom := by
  apply NatTrans.ext
  funext j
  let X := D.obj (M.obj (L.obj j))
  change ((𝟙 X).spectralSequenceMap data ≫ 𝟙 (X.spectralSequence data)) ≫
      𝟙 (X.spectralSequence data) =
    𝟙 (X.spectralSequence data) ≫ 𝟙 (X.spectralSequence data)
  simp only [Hom.spectralSequenceMap_id, Category.id_comp]

/-- Opposite support at each reindexed object follows from its original support. -/
local instance reindexedOppositeDiagram_support
    (data : SpectralSequenceDataCore I c r₀)
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    ∀ j, ((D.op ⋙ opFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (D.obj (Opposite.unop j)).op.HasSpectralSequence data.op
    infer_instance

/-- Unop support at each reindexed object follows from its original support. -/
local instance reindexedUnopDiagram_support
    (data : SpectralSequenceDataCore I c r₀)
    (D : J₁ ⥤ SpectralObject Cᵒᵖ I) [∀ j, (D.obj j).HasSpectralSequence data] :
    ∀ j, ((D.op ⋙ unopFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (D.obj (Opposite.unop j)).unop.HasSpectralSequence data.op
    infer_instance

/-- Full opposite comparison commutes with arbitrary reindexing. The two paths
use native opposite-composition and associator isomorphisms, and the inverse
reindexing comparison supplies the correctly directed opposite transformation. -/
theorem opSpectralSequenceDiagramIso_whiskerLeft
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁)
    (D : J₁ ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    let V := opFunctor (C := C) (I := I)
    let W := CategoryTheory.SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀)
    let e := Functor.isoWhiskerRight (Functor.opComp L D) V ≪≫
      Functor.associator L.op D.op V
    let f := Functor.isoWhiskerRight
        (Functor.opComp L (spectralSequenceDiagram data D)) W ≪≫
      Functor.associator L.op (spectralSequenceDiagram data D).op W
    (spectralSequenceDiagramMap data.op e.hom ≫
        (reindexSpectralSequenceDiagramIso data.op L.op (D.op ⋙ V)).hom) ≫
          Functor.whiskerLeft L.op (opSpectralSequenceDiagramIso data D).hom =
      ((opSpectralSequenceDiagramIso data (L ⋙ D)).hom ≫
          Functor.whiskerRight
            (NatTrans.op (reindexSpectralSequenceDiagramIso data L D).inv) W) ≫ f.hom := by
  let V := opFunctor (C := C) (I := I)
  let W := CategoryTheory.SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀)
  apply NatTrans.ext
  funext j
  let X := D.obj (L.obj (Opposite.unop j))
  change ((V.map (𝟙 (Opposite.op X)) ≫ 𝟙 X.op).spectralSequenceMap data.op ≫
      𝟙 (X.op.spectralSequence data.op)) ≫ (opSpectralSequenceIso data X).hom =
    ((opSpectralSequenceIso data X).hom ≫ W.map ((𝟙 (X.spectralSequence data)).op)) ≫
      (W.map (𝟙 (Opposite.op (X.spectralSequence data))) ≫ 𝟙 ((X.spectralSequence data).op))
  simp only [Functor.map_id, op_id, Hom.spectralSequenceMap_id,
    Category.id_comp, Category.comp_id]

/-- Full unop comparison commutes with the same arbitrary reindexing and the
native opposite-composition/associator maps, retaining the original recipe. -/
theorem unopSpectralSequenceDiagramIso_whiskerLeft
    (data : SpectralSequenceDataCore I c r₀) (L : J₀ ⥤ J₁)
    (D : J₁ ⥤ SpectralObject Cᵒᵖ I) [∀ j, (D.obj j).HasSpectralSequence data] :
    let V := unopFunctor (C := C) (I := I)
    let W := CategoryTheory.SpectralSequence.unopFunctor (C := C) (c := c) (r₀ := r₀)
    let e := Functor.isoWhiskerRight (Functor.opComp L D) V ≪≫
      Functor.associator L.op D.op V
    let f := Functor.isoWhiskerRight
        (Functor.opComp L (spectralSequenceDiagram data D)) W ≪≫
      Functor.associator L.op (spectralSequenceDiagram data D).op W
    (spectralSequenceDiagramMap data.op e.hom ≫
        (reindexSpectralSequenceDiagramIso data.op L.op (D.op ⋙ V)).hom) ≫
          Functor.whiskerLeft L.op (unopSpectralSequenceDiagramIso data D).hom =
      ((unopSpectralSequenceDiagramIso data (L ⋙ D)).hom ≫
          Functor.whiskerRight
            (NatTrans.op (reindexSpectralSequenceDiagramIso data L D).inv) W) ≫ f.hom := by
  let V := unopFunctor (C := C) (I := I)
  let W := CategoryTheory.SpectralSequence.unopFunctor (C := C) (c := c) (r₀ := r₀)
  apply NatTrans.ext
  funext j
  let X := D.obj (L.obj (Opposite.unop j))
  change ((V.map (𝟙 (Opposite.op X)) ≫ 𝟙 X.unop).spectralSequenceMap data.op ≫
      𝟙 (X.unop.spectralSequence data.op)) ≫ (unopSpectralSequenceIso data X).hom =
    ((unopSpectralSequenceIso data X).hom ≫ W.map ((𝟙 (X.spectralSequence data)).op)) ≫
      (W.map (𝟙 (Opposite.op (X.spectralSequence data))) ≫ 𝟙 ((X.spectralSequence data).unop))
  simp only [Functor.map_id, op_id, Hom.spectralSequenceMap_id,
    Category.id_comp, Category.comp_id]

end CategoryTheory.Abelian.SpectralObject
