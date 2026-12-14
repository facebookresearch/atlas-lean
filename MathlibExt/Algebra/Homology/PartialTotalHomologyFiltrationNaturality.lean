/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalBicomplexNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFiniteConvergence

/-!
# Bicomplex maps on the actual partial-total homology filtration

The original mapping-cone stage coordinates commute with a bicomplex map.
Taking images of its actual stage-to-total square gives a natural map of
the existing homology filtration. Its adjacent cokernel maps retain the
original quotient projections, including the negative predecessor at zero.

No invertibility is imposed on the bicomplex map. The filtration maps are
native image maps, and the graded maps are native cokernel maps; neither is
defined by transport through a desired comparison isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L M : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

set_option backward.isDefEq.respectTransparency false in
/-- The actual spectral-object morphism preserves the original bottom-to-stage
homology comparison at every completed stage. -/
@[reassoc]
theorem partialTotalSpectralStageHomologyIso_hom_bicomplex_naturality
    (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).hom (-(n : ℤ))).app
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) ≫
      (L.partialTotalSpectralStageHomologyIso n i).hom =
    (K.partialTotalSpectralStageHomologyIso n i).hom ≫
      HomologicalComplex.homologyMap
        ((partialTotalEIntFiltrationNatTrans φ).app i) n := by
  let η := partialTotalCochainFiltrationNatTrans φ
  let f := K.partialTotalCochainFiltration.map
    (homOfLE (show (⊥ : EInt) ≤ i from bot_le))
  let f' := L.partialTotalCochainFiltration.map
    (homOfLE (show (⊥ : EInt) ≤ i from bot_le))
  have hH := partialTotalSpectralObjectMap_hom_mappingCone φ (-(n : ℤ))
    (show (⊥ : EInt) ≤ i from bot_le)
  have hCone := CochainComplex.mappingConeZeroSourceHomologyIso_hom_naturality
    f f' K.isZero_partialTotalCochainFiltration_obj_bot
    L.isZero_partialTotalCochainFiltration_obj_bot (η.app ⊥) (η.app i)
    (η.naturality (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) (-(n : ℤ))
  have hExtend := HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := (partialTotalEIntFiltrationNatTrans φ).app i)
    (e := ComplexShape.embeddingDownNat) (j := n) (j' := -(n : ℤ)) rfl
  dsimp only [partialTotalSpectralStageHomologyIso, Iso.trans_hom]
  rw [reassoc_of% hH, reassoc_of% hCone]
  simpa only [η, f, f', Category.assoc, partialTotalCochainFiltrationNatTrans_app] using
    (((K.partialTotalSpectralObjectHObjIso (-(n : ℤ))
      (show (⊥ : EInt) ≤ i from bot_le)).hom ≫
        (CochainComplex.mappingConeZeroSourceHomologyIso f
          K.isZero_partialTotalCochainFiltration_obj_bot (-(n : ℤ))).hom) ≫= hExtend)

/-- The map of actual stage homology diagrams induced by a bicomplex map. -/
def partialTotalHomologyNatTrans (φ : K ⟶ L) (n : ℕ) :
    K.partialTotalHomologyFunctor n ⟶ L.partialTotalHomologyFunctor n :=
  Functor.whiskerRight (partialTotalEIntFiltrationNatTrans φ)
    (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n)

/-- The component is the original completed-stage homology map. -/
@[simp]
theorem partialTotalHomologyNatTrans_app (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    (partialTotalHomologyNatTrans φ n).app i =
      HomologicalComplex.homologyMap
        ((partialTotalEIntFiltrationNatTrans φ).app i) n := rfl

/-- The actual stage homology map preserves the original map into total
homology. This square is obtained by applying homology to the cocone square. -/
@[reassoc]
theorem partialTotalHomologyNatTrans_toTotal (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    (partialTotalHomologyNatTrans φ n).app i ≫ (L.partialTotalHomologyToTotal n).app i =
      (K.partialTotalHomologyToTotal n).app i ≫
        HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n := by
  change HomologicalComplex.homologyMap
      ((partialTotalEIntFiltrationNatTrans φ).app i) n ≫
        HomologicalComplex.homologyMap (partialTotalEIntFiltrationι L i) n =
    HomologicalComplex.homologyMap (partialTotalEIntFiltrationι K i) n ≫
      HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
    (partialTotalEIntFiltrationNatTrans_toTotal φ i)

/-- The native image map on a step of the existing homology filtration. -/
def partialTotalHomologyFiltrationMapComponent (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    (K.partialTotalHomologyFiltration n).obj i ⟶
      (L.partialTotalHomologyFiltration n).obj i :=
  image.map (Arrow.homMk'
    ((partialTotalHomologyNatTrans φ n).app i)
    (HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n)
    (partialTotalHomologyNatTrans_toTotal φ n i))

/-- The filtration-step image map preserves the original inclusion into total
homology. This is the characteristic equation of the native image map. -/
@[reassoc]
theorem partialTotalHomologyFiltrationMapComponent_ι
    (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    partialTotalHomologyFiltrationMapComponent φ n i ≫
        (L.partialTotalHomologyFiltration n).ι.app i =
      (K.partialTotalHomologyFiltration n).ι.app i ≫
        HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n :=
  image.map_ι _

/-- The native image maps form a natural transformation of the original
homology-filtration diagrams, without injectivity of the bicomplex map. -/
def partialTotalHomologyFiltrationNatTrans (φ : K ⟶ L) (n : ℕ) :
    (K.partialTotalHomologyFiltration n).diagram ⟶
      (L.partialTotalHomologyFiltration n).diagram where
  app i := partialTotalHomologyFiltrationMapComponent φ n i
  naturality {i j} f := by
    apply (cancel_mono ((L.partialTotalHomologyFiltration n).ι.app j)).1
    simp only [Category.assoc, partialTotalHomologyFiltrationMapComponent_ι,
      partialTotalHomologyFiltrationMapComponent_ι_assoc,
      K.partialTotalHomologyFiltration_map_comp_ι_assoc n (leOfHom f),
      L.partialTotalHomologyFiltration_map_comp_ι n (leOfHom f)]

/-- The filtration-step maps preserve identity bicomplex morphisms. -/
@[simp]
theorem partialTotalHomologyFiltrationMapComponent_id (n : ℕ) (i : EInt) :
    partialTotalHomologyFiltrationMapComponent (𝟙 K) n i = 𝟙 _ := by
  apply (cancel_mono ((K.partialTotalHomologyFiltration n).ι.app i)).1
  simp only [partialTotalHomologyFiltrationMapComponent_ι, total.map_id,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp]

/-- The filtration-step maps preserve the actual composition of bicomplex maps. -/
@[reassoc]
theorem partialTotalHomologyFiltrationMapComponent_comp
    (φ : K ⟶ L) (ψ : L ⟶ M) (n : ℕ) (i : EInt) :
    partialTotalHomologyFiltrationMapComponent (φ ≫ ψ) n i =
      partialTotalHomologyFiltrationMapComponent φ n i ≫
        partialTotalHomologyFiltrationMapComponent ψ n i := by
  apply (cancel_mono ((M.partialTotalHomologyFiltration n).ι.app i)).1
  simp only [Category.assoc, partialTotalHomologyFiltrationMapComponent_ι,
    partialTotalHomologyFiltrationMapComponent_ι_assoc, total.map_comp,
    HomologicalComplex.homologyMap_comp]

/-- A bicomplex morphism gives the native map between the actual adjacent
cokernel graded pieces. The square is the earned filtration naturality law. -/
def partialTotalHomologyGradedMap (φ : K ⟶ L) (n p : ℕ) :
    K.partialTotalHomologyGradedPiece n p ⟶ L.partialTotalHomologyGradedPiece n p :=
  cokernel.map (K.partialTotalHomologyFiltrationAdjacentHom n p)
    (L.partialTotalHomologyFiltrationAdjacentHom n p)
    (partialTotalHomologyFiltrationMapComponent φ n (partialTotalHomologyPreviousIndex p))
    (partialTotalHomologyFiltrationMapComponent φ n ((p : ℤ) : EInt))
    ((partialTotalHomologyFiltrationNatTrans φ n).naturality
      (homOfLE (partialTotalHomologyPreviousIndex_le p)))

/-- The graded map preserves the original quotient projection at every index,
including the zero index with its negative predecessor. -/
@[reassoc]
theorem partialTotalHomologyGradedπ_map (φ : K ⟶ L) (n p : ℕ) :
    K.partialTotalHomologyGradedπ n p ≫ partialTotalHomologyGradedMap φ n p =
      partialTotalHomologyFiltrationMapComponent φ n ((p : ℤ) : EInt) ≫
        L.partialTotalHomologyGradedπ n p := by
  apply cokernel.π_desc

/-- The actual graded maps preserve identity bicomplex morphisms. -/
@[simp]
theorem partialTotalHomologyGradedMap_id (n p : ℕ) :
    partialTotalHomologyGradedMap (𝟙 K) n p = 𝟙 _ := by
  apply (cancel_epi (K.partialTotalHomologyGradedπ n p)).1
  simp only [partialTotalHomologyGradedπ_map, partialTotalHomologyFiltrationMapComponent_id,
    Category.comp_id, Category.id_comp]

/-- The actual graded maps preserve composition of bicomplex morphisms. -/
@[reassoc]
theorem partialTotalHomologyGradedMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) (n p : ℕ) :
    partialTotalHomologyGradedMap (φ ≫ ψ) n p =
      partialTotalHomologyGradedMap φ n p ≫ partialTotalHomologyGradedMap ψ n p := by
  apply (cancel_epi (K.partialTotalHomologyGradedπ n p)).1
  simp only [Category.assoc, partialTotalHomologyGradedπ_map,
    partialTotalHomologyGradedπ_map_assoc, partialTotalHomologyFiltrationMapComponent_comp]

end HomologicalComplex₂
