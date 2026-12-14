/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalStablePageNaturality

/-!
# Functorial partial-total spectral sequences and their original comparisons

The actual completed-diagram maps preserve identity and composition. Native
mapping-cone functoriality gives these laws for Main's existing spectral-object
maps. The already constructed full sequence map then makes the original
partial-total sequence functorial in a bicomplex.

The second-page, canonical-term and stable-page comparisons form natural
isomorphisms for these actual functors. Their target maps are the original
vertical-homology and cokernel graded maps, including noninvertible bicomplex
maps. No new choice of pages, homology data or spectral map is made.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L M : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "c" => fun r : ℤ ↦ ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩

/-- The original natural partial-total map preserves the identity diagram map. -/
@[simp]
theorem partialTotalFunctorMap_id : partialTotalFunctorMap (𝟙 K) = 𝟙 K.partialTotalFunctor := by
  apply NatTrans.ext
  funext p
  exact K.partialTotalHom_id p

/-- The original natural partial-total map preserves composition. -/
theorem partialTotalFunctorMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    partialTotalFunctorMap (φ ≫ ψ) = partialTotalFunctorMap φ ≫ partialTotalFunctorMap ψ := by
  apply NatTrans.ext
  funext p
  exact K.partialTotalHom_comp φ ψ p

/-- The actual completed-diagram transformation preserves identities. -/
@[simp]
theorem partialTotalEIntFiltrationNatTrans_id :
    partialTotalEIntFiltrationNatTrans (𝟙 K) = 𝟙 K.partialTotalEIntFiltration := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => rfl
  | coe a =>
      change (Functor.nonnegativeIntExtensionNatTrans (partialTotalFunctorMap (𝟙 K))).app a = 𝟙 _
      rw [partialTotalFunctorMap_id, Functor.nonnegativeIntExtensionNatTrans_id]
  | top => exact total.map_id K (ComplexShape.down ℕ)

/-- The actual completed-diagram transformation preserves composition. -/
theorem partialTotalEIntFiltrationNatTrans_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    partialTotalEIntFiltrationNatTrans (φ ≫ ψ) =
      partialTotalEIntFiltrationNatTrans φ ≫ partialTotalEIntFiltrationNatTrans ψ := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => simp only [NatTrans.comp_app, partialTotalEIntFiltrationNatTrans_app_bot,
      Category.comp_id]
  | coe a =>
      change (Functor.nonnegativeIntExtensionNatTrans (partialTotalFunctorMap (φ ≫ ψ))).app a =
        (Functor.nonnegativeIntExtensionNatTrans (partialTotalFunctorMap φ)).app a ≫
          (Functor.nonnegativeIntExtensionNatTrans (partialTotalFunctorMap ψ)).app a
      simpa only [partialTotalFunctorMap_comp, NatTrans.comp_app] using
        congrArg (fun η ↦ η.app a)
          (Functor.nonnegativeIntExtensionNatTrans_comp
            (partialTotalFunctorMap φ) (partialTotalFunctorMap ψ))
  | top => exact total.map_comp φ ψ (ComplexShape.down ℕ)

private theorem cochainNatTrans_id :
    partialTotalCochainFiltrationNatTrans (𝟙 K) = 𝟙 K.partialTotalCochainFiltration := by
  apply NatTrans.ext
  funext i
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  change E.map ((partialTotalEIntFiltrationNatTrans (𝟙 K)).app i) = 𝟙 _
  simpa only [partialTotalEIntFiltrationNatTrans_id, NatTrans.id_app] using
    E.map_id (K.partialTotalEIntFiltration.obj i)

private theorem cochainNatTrans_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    partialTotalCochainFiltrationNatTrans (φ ≫ ψ) =
      partialTotalCochainFiltrationNatTrans φ ≫ partialTotalCochainFiltrationNatTrans ψ := by
  apply NatTrans.ext
  funext i
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  change E.map ((partialTotalEIntFiltrationNatTrans (φ ≫ ψ)).app i) =
    E.map ((partialTotalEIntFiltrationNatTrans φ).app i) ≫
      E.map ((partialTotalEIntFiltrationNatTrans ψ).app i)
  simpa only [partialTotalEIntFiltrationNatTrans_comp, NatTrans.comp_app] using
    E.map_comp ((partialTotalEIntFiltrationNatTrans φ).app i)
      ((partialTotalEIntFiltrationNatTrans ψ).app i)

private theorem completeConeNatTrans_id :
    horizontalCompleteFiltrationMappingConeNatTrans (𝟙 K) =
      𝟙 (K.partialTotalCochainFiltration.mapComposableArrows 1 ⋙
        HomotopyCategory.composableArrowsFunctor C) := by
  have hη : horizontalCompleteFiltrationCochainDiagramNatTrans (𝟙 K) =
      𝟙 K.partialTotalCochainFiltration := by
    rw [← partialTotalCochainFiltrationNatTrans_eq_completeNatTrans, cochainNatTrans_id]
  apply NatTrans.ext
  funext D
  dsimp only [horizontalCompleteFiltrationMappingConeNatTrans]
  simpa only [hη, NatTrans.id_app] using
    CochainComplex.mappingCone.map_id (K.partialTotalCochainFiltration.map (D.map' 0 1))

private theorem completeConeNatTrans_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    horizontalCompleteFiltrationMappingConeNatTrans (φ ≫ ψ) =
      horizontalCompleteFiltrationMappingConeNatTrans φ ≫
        horizontalCompleteFiltrationMappingConeNatTrans ψ := by
  have hη : horizontalCompleteFiltrationCochainDiagramNatTrans (φ ≫ ψ) =
      horizontalCompleteFiltrationCochainDiagramNatTrans φ ≫
        horizontalCompleteFiltrationCochainDiagramNatTrans ψ := by
    rw [← partialTotalCochainFiltrationNatTrans_eq_completeNatTrans,
      ← partialTotalCochainFiltrationNatTrans_eq_completeNatTrans,
      ← partialTotalCochainFiltrationNatTrans_eq_completeNatTrans, cochainNatTrans_comp]
  apply NatTrans.ext
  funext D
  let η := horizontalCompleteFiltrationCochainDiagramNatTrans φ
  let θ := horizontalCompleteFiltrationCochainDiagramNatTrans ψ
  let ζ := horizontalCompleteFiltrationCochainDiagramNatTrans (φ ≫ ψ)
  let A := (K.partialTotalCochainFiltration.mapComposableArrows 1).obj D
  let B := (L.partialTotalCochainFiltration.mapComposableArrows 1).obj D
  let T := (M.partialTotalCochainFiltration.mapComposableArrows 1).obj D
  let a : A ⟶ B := homMk₁ (η.app (D.obj 0)) (η.app (D.obj 1)) (η.naturality (D.map' 0 1))
  let b : B ⟶ T := homMk₁ (θ.app (D.obj 0)) (θ.app (D.obj 1)) (θ.naturality (D.map' 0 1))
  let z : A ⟶ T := homMk₁ (ζ.app (D.obj 0)) (ζ.app (D.obj 1)) (ζ.naturality (D.map' 0 1))
  have hz : z = a ≫ b := by
    apply hom_ext₁
    · exact congrArg (fun τ ↦ τ.app (D.obj 0)) hη
    · exact congrArg (fun τ ↦ τ.app (D.obj 1)) hη
  change (HomotopyCategory.composableArrowsFunctor C).map z =
    (HomotopyCategory.composableArrowsFunctor C).map a ≫
      (HomotopyCategory.composableArrowsFunctor C).map b
  simpa only [hz] using (HomotopyCategory.composableArrowsFunctor C).map_comp a b

set_option backward.isDefEq.respectTransparency false in
/-- Main's original mapping-cone spectral-object map preserves identities. -/
@[simp]
theorem partialTotalSpectralObjectMap_id :
    horizontalCompleteFiltrationSpectralObjectMap (𝟙 K) = 𝟙 K.partialTotalSpectralObject := by
  apply CategoryTheory.Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext
  funext D
  change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      ((horizontalCompleteFiltrationMappingConeNatTrans (𝟙 K)).app D)) = 𝟙 _
  simp only [completeConeNatTrans_id, NatTrans.id_app, Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- Main's original mapping-cone spectral-object map preserves composition. -/
theorem partialTotalSpectralObjectMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    horizontalCompleteFiltrationSpectralObjectMap (φ ≫ ψ) =
      horizontalCompleteFiltrationSpectralObjectMap φ ≫
        horizontalCompleteFiltrationSpectralObjectMap ψ := by
  apply CategoryTheory.Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext
  funext D
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  change H.map (Q.map ((horizontalCompleteFiltrationMappingConeNatTrans (φ ≫ ψ)).app D)) =
    H.map (Q.map ((horizontalCompleteFiltrationMappingConeNatTrans φ).app D)) ≫
      H.map (Q.map ((horizontalCompleteFiltrationMappingConeNatTrans ψ).app D))
  simp only [completeConeNatTrans_comp, NatTrans.comp_app, Functor.map_comp]

/-- The actual partial-total spectral object is functorial in the bicomplex,
with Main's original mapping-cone morphism as its map. -/
def partialTotalSpectralObjectFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      CategoryTheory.Abelian.SpectralObject C EInt where
  obj K := K.partialTotalSpectralObject
  map φ := horizontalCompleteFiltrationSpectralObjectMap φ
  map_id _ := partialTotalSpectralObjectMap_id
  map_comp φ ψ := partialTotalSpectralObjectMap_comp φ ψ

/-- The actual full partial-total spectral sequence is functorial in the
bicomplex, using the already constructed native sequence map. -/
def partialTotalSpectralSequenceFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      CategoryTheory.SpectralSequence C c 1 where
  obj K := K.partialTotalSpectralObject.spectralSequence core
  map φ := partialTotalSpectralSequenceMap φ
  map_id K := by
    change (horizontalCompleteFiltrationSpectralObjectMap (𝟙 K)).spectralSequenceMap core = _
    rw [partialTotalSpectralObjectMap_id,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]
  map_comp φ ψ := by
    change (horizontalCompleteFiltrationSpectralObjectMap (φ ≫ ψ)).spectralSequenceMap core = _
    rw [partialTotalSpectralObjectMap_comp,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

/-- Evaluation of an actual partial-total page at a fixed bidegree. -/
def partialTotalPageObjectFunctor (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤ C :=
  partialTotalSpectralSequenceFunctor ⋙ CategoryTheory.SpectralSequence.pageFunctor C c 1 r hr ⋙
    HomologicalComplex.eval C (c r) (p, q)

/-- Horizontal homology of the shape-generic vertical-homology complex, with
the original bicomplex-induced homology maps. -/
def partialTotalVerticalHorizontalHomologyFunctor (p q : ℕ) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤ C :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) p

/-- The original second-page comparison is a natural isomorphism for the
actual page and iterated-homology functors. -/
def partialTotalSecondPageVerticalHorizontalHomologyNatIso (p q : ℕ) :
    partialTotalPageObjectFunctor (C := C) 2 (by omega) p q ≅
      partialTotalVerticalHorizontalHomologyFunctor (C := C) p q :=
  NatIso.ofComponents (fun K ↦ K.partialTotalSecondPageVerticalHorizontalHomologyIso p q)
    (fun φ ↦ partialTotalSecondPageVerticalHorizontalHomologyIso_hom_naturality φ p q)

/-- The actual cokernel homology graded piece is functorial in the bicomplex. -/
def partialTotalHomologyGradedFunctor (n p : ℕ) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤ C where
  obj K := K.partialTotalHomologyGradedPiece n p
  map φ := partialTotalHomologyGradedMap φ n p
  map_id _ := partialTotalHomologyGradedMap_id n p
  map_comp φ ψ := partialTotalHomologyGradedMap_comp φ ψ n p

/-- The original canonical bottom-to-top spectral term is functorial through
the native fixed-`E` functor. -/
def partialTotalCanonicalGradedFunctor (n p : ℕ) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤ C :=
  partialTotalSpectralObjectFunctor ⋙ CategoryTheory.Abelian.SpectralObject.EFunctor
    (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p from bot_le))
    (homOfLE (partialTotalHomologyPreviousIndex_le p))
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (-(n : ℤ) + 1)

/-- The original canonical-term comparison is a natural isomorphism to the
actual cokernel graded functor. -/
def partialTotalCanonicalGradedNatIso (n p : ℕ) :
    partialTotalCanonicalGradedFunctor (C := C) n p ≅
      partialTotalHomologyGradedFunctor (C := C) n p :=
  NatIso.ofComponents (fun K ↦ K.partialTotalCanonicalGradedTermIso n p)
    (fun φ ↦ partialTotalCanonicalGradedTermIso_hom_naturality φ n p)

/-- The original finite stable-page comparison is a natural isomorphism for
the actual page and cokernel graded functors, with unchanged finite bounds. -/
def partialTotalStablePageHomologyGradedNatIso (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hlower : (p : ℤ) + 1 ≤ r) (hupper : (q : ℤ) + 2 ≤ r) :
    partialTotalPageObjectFunctor (C := C) r hr p q ≅
      partialTotalHomologyGradedFunctor (C := C) (p + q) p :=
  NatIso.ofComponents (fun K ↦ K.partialTotalStablePageHomologyGradedIso r hr p q hlower hupper)
    (fun φ ↦ partialTotalStablePageHomologyGradedIso_hom_naturality φ r hr p q hlower hupper)

end HomologicalComplex₂
