/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Opposite interval charts for full spectral-object sequence maps

The opposite and unop sequences of a spectral object retain its original
interval homology objects through their canonical page presentations. These
charts commute with every spectral-object map. The interval
degree remains explicit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (data : SpectralSequenceDataCore I c r₀)

unseal spectralSequence in
/-- The opposite page object is its interval homology
object in the opposite category, with the recipe indices and degree. -/
def oppositePageEIso (X : SpectralObject C I) [X.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((X.spectralSequence data).op).page r hr).X pq ≅
      Opposite.op (SpectralSequence.pageX X data r pq hr) := Iso.refl _

unseal spectralSequence in
/-- The unop page is the unop of the same interval
homology object, without replacing the spectral-object recipe. -/
def unopPageEIso (X : SpectralObject Cᵒᵖ I) [X.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((X.spectralSequence data).unop).page r hr).X pq ≅
      Opposite.unop (SpectralSequence.pageX X data r pq hr) := Iso.refl _

unseal spectralSequence in
/-- The full opposite sequence map is the opposite of the original
interval-homology map through the canonical page chart, at every page position. -/
@[reassoc]
theorem oppositePageEIso_naturality {X Y : SpectralObject C I}
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] (φ : X ⟶ Y)
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((CategoryTheory.SpectralSequence.opMap (φ.spectralSequenceMap data)).hom r hr).f pq ≫
        (oppositePageEIso data X r hr pq).hom =
      (oppositePageEIso data Y r hr pq).hom ≫
        (φ.pageMapComponent data r hr pq).op := by
  change (φ.pageMapComponent data r hr pq).op ≫ 𝟙 _ =
    𝟙 _ ≫ (φ.pageMapComponent data r hr pq).op
  exact (Category.comp_id _).trans (Category.id_comp _).symm

unseal spectralSequence in
/-- The full unop sequence map retains the unop of the original
interval-homology map, through the page presentation. -/
@[reassoc]
theorem unopPageEIso_naturality {X Y : SpectralObject Cᵒᵖ I}
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] (φ : X ⟶ Y)
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((CategoryTheory.SpectralSequence.unopMap (φ.spectralSequenceMap data)).hom r hr).f pq ≫
        (unopPageEIso data X r hr pq).hom =
      (unopPageEIso data Y r hr pq).hom ≫
        (φ.pageMapComponent data r hr pq).unop := by
  change (φ.pageMapComponent data r hr pq).unop ≫ 𝟙 _ =
    𝟙 _ ≫ (φ.pageMapComponent data r hr pq).unop
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Opposite spectral-object sequence maps preserve identity
full maps, through the existing original-map construction. -/
@[simp]
theorem oppositeSpectralSequenceMap_id (X : SpectralObject C I)
    [X.HasSpectralSequence data] :
    CategoryTheory.SpectralSequence.opMap ((𝟙 X).spectralSequenceMap data) =
      𝟙 (X.spectralSequence data).op := by
  rw [Hom.spectralSequenceMap_id, CategoryTheory.SpectralSequence.opMap_id]

/-- Opposite spectral-object sequence maps reverse composition
of the same full maps and retain the page recipe. -/
@[simp]
theorem oppositeSpectralSequenceMap_comp {X Y Z : SpectralObject C I}
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] [Z.HasSpectralSequence data]
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    CategoryTheory.SpectralSequence.opMap ((φ ≫ ψ).spectralSequenceMap data) =
      CategoryTheory.SpectralSequence.opMap (ψ.spectralSequenceMap data) ≫
        CategoryTheory.SpectralSequence.opMap (φ.spectralSequenceMap data) := by
  rw [Hom.spectralSequenceMap_comp, CategoryTheory.SpectralSequence.opMap_comp]

end CategoryTheory.Abelian.SpectralObject
