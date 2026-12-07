/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFirstPageRowNaturality
public import MathlibExt.Algebra.Homology.PartialTotalEndpointVanishing

/-!
# Naturality of actual partial-total endpoint homology
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

The original map of completed filtrations gives the map on endpoint
homology. Mapping-cone homology and its zero-source comparison identify it
with the homology of the same full-total map.

The degreewise vanishing of the omitted intervals also preserves the
native page maps. Endpoint stabilization therefore identifies every stable
page map with the map of the two successive images in total homology.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The endpoint map induced by the original completed-filtration map. -/
def partialTotalEndpointMap (φ : B ⟶ B') (n : ℕ) :
    B.partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ)) ⟶
      B'.partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ)) :=
  ((partialTotalSpectralObjectMap φ).hom (-(n : ℤ))).app
    (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))

/-- The native endpoint map is homology of the same full-total map. -/
@[reassoc]
lemma partialTotalSpectralAbutmentHomologyIso_naturality (φ : B ⟶ B') (n : ℕ) :
    partialTotalEndpointMap φ n ≫ (B'.partialTotalSpectralAbutmentHomologyIso n).hom =
      (B.partialTotalSpectralAbutmentHomologyIso n).hom ≫
        HomologicalComplex.homologyMap (total.map φ (.down ℕ)) n := by
  let η := partialTotalCochainFiltrationMap φ
  let f := B.partialTotalCochainFiltrationBottomTopMap
  let f' := B'.partialTotalCochainFiltrationBottomTopMap
  let a := η.app ⊥
  let b := η.app ⊤
  have hc : f ≫ b = a ≫ f' := η.naturality (homOfLE bot_le)
  let m := CochainComplex.mappingCone.map f f' a b hc
  let eX := B.partialTotalSpectralObjectHObjIso (-(n : ℤ)) (bot_le : (⊥ : EInt) ≤ ⊤)
  let eY := B'.partialTotalSpectralObjectHObjIso (-(n : ℤ)) (bot_le : (⊥ : EInt) ≤ ⊤)
  let zX := CochainComplex.mappingConeZeroSourceHomologyIso f
    B.isZero_partialTotalCochainFiltration_obj_bot (-(n : ℤ))
  let zY := CochainComplex.mappingConeZeroSourceHomologyIso f'
    B'.isZero_partialTotalCochainFiltration_obj_bot (-(n : ℤ))
  let tX : ((B.total (.down ℕ)).extend ComplexShape.embeddingDownNat).homology (-(n : ℤ)) ≅
      (B.total (.down ℕ)).homology n :=
    (B.total (.down ℕ)).extendHomologyIso ComplexShape.embeddingDownNat rfl
  let tY : ((B'.total (.down ℕ)).extend ComplexShape.embeddingDownNat).homology (-(n : ℤ)) ≅
      (B'.total (.down ℕ)).homology n :=
    (B'.total (.down ℕ)).extendHomologyIso ComplexShape.embeddingDownNat rfl
  have h₁ : partialTotalEndpointMap φ n ≫ eY.hom =
      eX.hom ≫ HomologicalComplex.homologyMap m (-(n : ℤ)) :=
    partialTotalSpectralObjectHObjIso_bicomplex_naturality φ (-(n : ℤ)) bot_le
  have h₂ := CochainComplex.mappingConeZeroSourceHomologyIso_hom_naturality f f'
    B.isZero_partialTotalCochainFiltration_obj_bot
    B'.isZero_partialTotalCochainFiltration_obj_bot a b hc (-(n : ℤ))
  have h₃ : HomologicalComplex.homologyMap b (-(n : ℤ)) ≫ tY.hom =
      tX.hom ≫ HomologicalComplex.homologyMap (total.map φ (.down ℕ)) n :=
    HomologicalComplex.extendHomologyIso_hom_naturality
      (φ := total.map φ (.down ℕ)) (e := ComplexShape.embeddingDownNat)
      (j := n) (j' := -(n : ℤ)) (hj' := rfl)
  have s₁ : CommSq eX.hom (partialTotalEndpointMap φ n)
      (HomologicalComplex.homologyMap m (-(n : ℤ))) eY.hom := ⟨h₁.symm⟩
  have s₂ : CommSq zX.hom (HomologicalComplex.homologyMap m (-(n : ℤ)))
      (HomologicalComplex.homologyMap b (-(n : ℤ))) zY.hom := ⟨h₂.symm⟩
  have s₃ : CommSq tX.hom (HomologicalComplex.homologyMap b (-(n : ℤ)))
      (HomologicalComplex.homologyMap (total.map φ (.down ℕ)) n) tY.hom := ⟨h₃.symm⟩
  simpa only [partialTotalSpectralAbutmentHomologyIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

end HomologicalComplex₂
