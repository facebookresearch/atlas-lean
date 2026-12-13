/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeE
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom

/-!
# Native page-object charts for opposite spectral objects

The reversed recipe uses the degree `-deg pq` and the four
interval endpoints in reverse order. The short complex defining each new
page object is the opposite defining short complex. Its canonical
homology comparison intertwines the components of the two full sequence maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (data : SpectralSequenceDataCore I c r₀)

private theorem reverse_recipe_first (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((orderDualEquivalence I).functor.map (homOfLE (data.op.le₀₁ r pq hr))).unop =
      homOfLE (data.le₂₃ r pq hr) := Subsingleton.elim _ _

private theorem reverse_recipe_middle (pq : K) :
    ((orderDualEquivalence I).functor.map (homOfLE (data.op.le₁₂ pq))).unop =
      homOfLE (data.le₁₂ pq) := Subsingleton.elim _ _

private theorem reverse_recipe_last (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((orderDualEquivalence I).functor.map (homOfLE (data.op.le₂₃ r pq hr))).unop =
      homOfLE (data.le₀₁ r pq hr) := Subsingleton.elim _ _

private theorem definingShortComplex_op_eq (X : SpectralObject C I)
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    X.op.shortComplex (homOfLE (data.op.le₀₁ r pq hr))
        (homOfLE (data.op.le₁₂ pq)) (homOfLE (data.op.le₂₃ r pq hr))
        (data.op.deg pq - 1) (data.op.deg pq) (data.op.deg pq + 1)
        (sub_add_cancel _ _) rfl =
      (X.shortComplex (homOfLE (data.le₀₁ r pq hr))
        (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
        (sub_add_cancel _ _) rfl).op := by
  have h₀ : -(-data.deg pq - 1) = data.deg pq + 1 := by omega
  have h₁ : -(-data.deg pq) = data.deg pq := neg_neg _
  have h₂ : -(-data.deg pq + 1) = data.deg pq - 1 := by omega
  simp only [shortComplex, op_H_obj, op_δ, SpectralSequenceDataCore.op_deg,
    h₀, h₁, h₂, reverse_recipe_first, reverse_recipe_middle, reverse_recipe_last,
    ShortComplex.op]

/-- The short complex defining the reversed page object compares
with the opposite defining complex at degree `deg pq`. -/
def opPageDefiningShortComplexIso (X : SpectralObject C I)
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    X.op.shortComplex (homOfLE (data.op.le₀₁ r pq hr))
        (homOfLE (data.op.le₁₂ pq)) (homOfLE (data.op.le₂₃ r pq hr))
        (data.op.deg pq - 1) (data.op.deg pq) (data.op.deg pq + 1)
        (sub_add_cancel _ _) rfl ≅
      (X.shortComplex (homOfLE (data.le₀₁ r pq hr))
        (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
        (sub_add_cancel _ _) rfl).op := by
  exact eqToIso (by exact definingShortComplex_op_eq data X r hr pq)

private theorem opPageDefiningShortComplexIso_naturality
    {X Y : SpectralObject C I} (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (opMap φ).shortComplexMap (homOfLE (data.op.le₀₁ r pq hr))
        (homOfLE (data.op.le₁₂ pq)) (homOfLE (data.op.le₂₃ r pq hr))
        (data.op.deg pq - 1) (data.op.deg pq) (data.op.deg pq + 1)
        (sub_add_cancel _ _) rfl ≫ (opPageDefiningShortComplexIso data X r hr pq).hom =
      (opPageDefiningShortComplexIso data Y r hr pq).hom ≫
        ShortComplex.opMap (φ.shortComplexMap (homOfLE (data.le₀₁ r pq hr))
          (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
          (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
          (sub_add_cancel _ _) rfl) := by
  have h₀ : -(-data.deg pq - 1) = data.deg pq + 1 := by omega
  have h₁ : -(-data.deg pq) = data.deg pq := neg_neg _
  have h₂ : -(-data.deg pq + 1) = data.deg pq - 1 := by omega
  simp only [opPageDefiningShortComplexIso, shortComplex, op_H_obj, op_δ,
    Hom.shortComplexMap, opMap_hom_app, SpectralSequenceDataCore.op_deg,
    h₀, h₁, h₂, reverse_recipe_first, reverse_recipe_middle, reverse_recipe_last,
    ShortComplex.op, ShortComplex.opMap, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

unseal spectralSequence in
/-- The page object of the reversed spectral object compares
to the opposite page through the defining short-complex homology chart. -/
def opSpectralSequencePageXIso (X : SpectralObject C I) [X.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((X.op.spectralSequence data.op).page r hr).X pq ≅
      (((X.spectralSequence data).op).page r hr).X pq :=
  (ShortComplex.homologyFunctor Cᵒᵖ).mapIso
      (opPageDefiningShortComplexIso data X r hr pq) ≪≫
    (X.shortComplex (homOfLE (data.le₀₁ r pq hr))
      (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
      (sub_add_cancel _ _) rfl).homologyOpIso

unseal spectralSequence in
/-- The canonical page-object chart intertwines the full
map of the opposite spectral object with the full opposite sequence map. -/
@[reassoc]
theorem opSpectralSequencePageXIso_naturality {X Y : SpectralObject C I}
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data]
    (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((opMap φ).spectralSequenceMap data.op).hom r hr).f pq ≫
        (opSpectralSequencePageXIso data X r hr pq).hom =
      (opSpectralSequencePageXIso data Y r hr pq).hom ≫
        ((CategoryTheory.SpectralSequence.opMap (φ.spectralSequenceMap data)).hom r hr).f pq := by
  have h := (ShortComplex.homologyFunctor Cᵒᵖ).congr_map
    (opPageDefiningShortComplexIso_naturality data φ r hr pq)
  simp only [Functor.map_comp] at h
  change ShortComplex.homologyMap _ ≫
      ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (X.shortComplex (homOfLE (data.le₀₁ r pq hr))
          (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
          (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
          (sub_add_cancel _ _) rfl).homologyOpIso.hom) =
    ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (Y.shortComplex (homOfLE (data.le₀₁ r pq hr))
          (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
          (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
          (sub_add_cancel _ _) rfl).homologyOpIso.hom) ≫ (ShortComplex.homologyMap _).op
  rw [← Category.assoc, h, Category.assoc,
    ShortComplex.homologyOpIso_hom_naturality, ← Category.assoc]

local instance unop_page_coefficient_additive : (unopUnop C).Additive where
  map_add := by
    intro X Y f g
    change (f + g).unop.unop = f.unop.unop + g.unop.unop
    rw [unop_add, unop_add]

local instance unop_page_coefficient_preservesHomology : (unopUnop C).PreservesHomology := inferInstance

/-- The page object of the unop spectral object compares with the
unop page using the exact double-opposite coefficient comparison. -/
def unopSpectralSequencePageXIso (X : SpectralObject Cᵒᵖ I)
    [X.HasSpectralSequence data] (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((X.unop.spectralSequence data.op).page r hr).X pq ≅
      (((X.spectralSequence data).unop).page r hr).X pq :=
  (HomologicalComplex.Hom.isoApp
      ((unopUnop C).mapSpectralObjectSpectralSequencePageIso X.op data.op r hr) pq).symm ≪≫
    (unopUnop C).mapIso (opSpectralSequencePageXIso data X r hr pq)

/-- Unop page-object charts intertwine the full unop
spectral-object map and the full unop sequence map. -/
@[reassoc]
theorem unopSpectralSequencePageXIso_naturality {X Y : SpectralObject Cᵒᵖ I}
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data]
    (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((unopMap φ).spectralSequenceMap data.op).hom r hr).f pq ≫
        (unopSpectralSequencePageXIso data X r hr pq).hom =
      (unopSpectralSequencePageXIso data Y r hr pq).hom ≫
        ((CategoryTheory.SpectralSequence.unopMap (φ.spectralSequenceMap data)).hom r hr).f pq := by
  let U := unopUnop C
  let eX := HomologicalComplex.Hom.isoApp
    (U.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr) pq
  let eY := HomologicalComplex.Hom.isoApp
    (U.mapSpectralObjectSpectralSequencePageIso Y.op data.op r hr) pq
  let a := (((opMap φ).spectralSequenceMap data.op).hom r hr).f pq
  let b := (((unopMap φ).spectralSequenceMap data.op).hom r hr).f pq
  have hU := U.mapSpectralObjectSpectralSequenceIso_full_naturality data.op (opMap φ)
  have hf := congrArg (fun f => (f.hom r hr).f pq) hU
  change U.map a ≫ eX.hom = eY.hom ≫ b at hf
  have hi : b ≫ eX.inv = eY.inv ≫ U.map a := by
    apply (cancel_mono eX.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hf, Iso.inv_hom_id_assoc]
  have hc := U.congr_map (opSpectralSequencePageXIso_naturality data φ r hr pq)
  simp only [U.map_comp] at hc
  change b ≫ (eX.inv ≫ U.map ((opSpectralSequencePageXIso data X r hr pq).hom)) =
    (eY.inv ≫ U.map ((opSpectralSequencePageXIso data Y r hr pq).hom)) ≫
      U.map (((CategoryTheory.SpectralSequence.opMap (φ.spectralSequenceMap data)).hom r hr).f pq)
  rw [← Category.assoc, hi, Category.assoc, hc, ← Category.assoc]

end CategoryTheory.Abelian.SpectralObject
