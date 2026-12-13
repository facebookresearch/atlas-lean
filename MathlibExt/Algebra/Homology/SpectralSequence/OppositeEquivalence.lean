/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.Opposite

/-!
# Round trips for opposite full spectral sequences

The opposite and unop homology comparisons cancel in the successor
isomorphisms. The resulting full round-trip comparisons have identity page
maps and are natural for all full morphisms. Opposite transport
detects isomorphisms through the pagewise criterion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uK

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}

/-- Opposite followed by unop restores the successor map by
cancelling the same canonical opposite-homology comparison. -/
theorem unop_op_iso_hom (X : SpectralSequence C c r₀)
    (r r' : ℤ) (i : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (X.op.unop.iso r r' i hrr' hr).hom = (X.iso r r' i hrr' hr).hom := by
  change ((X.page r hr).op.homologyUnop i).hom ≫
      (((X.page r hr).homologyOp i ≪≫ (X.iso r r' i hrr' hr).symm.op).inv).unop = _
  simp only [HomologicalComplex.homologyUnop, HomologicalComplex.unop_op,
    Iso.unop_hom, Iso.trans_inv, Iso.op_inv, Iso.symm_inv,
    unop_comp, Quiver.Hom.unop_op]
  rw [← Category.assoc, ← unop_comp, Iso.inv_hom_id, unop_id, Category.id_comp]

/-- Unop followed by opposite restores the successor through
the same homology comparison and its inverse. -/
theorem op_unop_iso_hom (X : SpectralSequence Cᵒᵖ c r₀)
    (r r' : ℤ) (i : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (X.unop.op.iso r r' i hrr' hr).hom = (X.iso r r' i hrr' hr).hom := by
  change ((X.page r hr).unop.homologyOp i).hom ≫
      (((X.page r hr).homologyUnop i ≪≫ (X.iso r r' i hrr' hr).symm.unop).inv).op = _
  simp only [HomologicalComplex.homologyUnop, Iso.trans_inv, Iso.unop_inv,
    Iso.symm_inv, op_comp, Quiver.Hom.op_unop]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The full opposite-unop round trip compares with the spectral
sequence through identity maps on all page complexes. -/
def unopOpIso (X : SpectralSequence C c r₀) : X.op.unop ≅ X where
  hom :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id,
          unop_op_iso_hom] }
  inv :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id,
          unop_op_iso_hom] }
  hom_inv_id := by
    apply hom_ext
    intro r hr
    exact Category.id_comp _
  inv_hom_id := by
    apply hom_ext
    intro r hr
    exact Category.id_comp _

/-- The full unop-op round trip compares with the opposite-category
sequence through identity maps of its pages. -/
def opUnopIso (X : SpectralSequence Cᵒᵖ c r₀) : X.unop.op ≅ X where
  hom :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id,
          op_unop_iso_hom] }
  inv :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id,
          op_unop_iso_hom] }
  hom_inv_id := by
    apply hom_ext
    intro r hr
    exact Category.id_comp _
  inv_hom_id := by
    apply hom_ext
    intro r hr
    exact Category.id_comp _

/-- Every page of the opposite-unop comparison is the identity. -/
@[simp]
theorem unopOpIso_hom_hom (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (unopOpIso X).hom.hom r hr = 𝟙 (X.page r hr) := rfl

/-- Every page of the unop-op comparison is the identity. -/
@[simp]
theorem opUnopIso_hom_hom (X : SpectralSequence Cᵒᵖ c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (opUnopIso X).hom.hom r hr = 𝟙 (X.page r hr) := rfl

/-- Opposite-unop transport of a full morphism commutes with the actual
round-trip comparison, preserving the full map. -/
@[reassoc]
theorem unopOpIso_naturality {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    unopMap (opMap φ) ≫ (unopOpIso Y).hom = (unopOpIso X).hom ≫ φ := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  change ((φ.hom r hr).f i).op.unop ≫ 𝟙 _ = 𝟙 _ ≫ (φ.hom r hr).f i
  rw [Quiver.Hom.unop_op, Category.comp_id, Category.id_comp]

/-- Unop-op transport preserves the opposite-category full map
through the canonical round-trip comparison. -/
@[reassoc]
theorem opUnopIso_naturality {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) :
    opMap (unopMap φ) ≫ (opUnopIso Y).hom = (opUnopIso X).hom ≫ φ := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  change ((φ.hom r hr).f i).unop.op ≫ 𝟙 _ = 𝟙 _ ≫ (φ.hom r hr).f i
  rw [Quiver.Hom.op_unop, Category.comp_id, Category.id_comp]

/-- The opposite full-sequence functor is faithful by the faithful
opposite-complex functors on every page. -/
instance opFunctor_faithful : (opFunctor (C := C) (c := c) (r₀ := r₀)).Faithful where
  map_injective φ ψ h := by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    intro r hr
    apply Quiver.Hom.op_inj
    exact (HomologicalComplex.opFunctor C (c r)).map_injective
      (congrArg (fun f => f.hom r hr) h)

/-- The unop full-sequence functor is faithful by the unop complex
functors on each page. -/
instance unopFunctor_faithful : (unopFunctor (C := C) (c := c) (r₀ := r₀)).Faithful where
  map_injective φ ψ h := by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    intro r hr
    apply Quiver.Hom.op_inj
    exact (HomologicalComplex.unopFunctor C (c r)).map_injective
      (congrArg (fun f => f.hom r hr) h)

/-- Opposite full transport detects invertibility through the original
pagewise criterion and the opposite-complex equivalences. -/
theorem isIso_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    IsIso (opMap φ) ↔ IsIso φ := by
  constructor
  · intro h
    letI := h
    apply (isIso_iff_isIso_hom φ).2
    intro r hr
    let P := pageFunctor Cᵒᵖ (fun s => (c s).symm) r₀ r hr
    letI : IsIso ((HomologicalComplex.opFunctor C (c r)).map (φ.hom r hr).op) :=
      inferInstanceAs (IsIso (P.map (opMap φ)))
    letI : IsIso (φ.hom r hr).op :=
      isIso_of_reflects_iso (φ.hom r hr).op (HomologicalComplex.opFunctor C (c r))
    exact isIso_of_op (φ.hom r hr)
  · intro h
    letI := h
    apply (isIso_iff_isIso_hom (opMap φ)).2
    intro r hr
    letI : IsIso (φ.hom r hr) :=
      inferInstanceAs (IsIso ((pageFunctor C c r₀ r hr).map φ))
    exact inferInstanceAs (IsIso
      ((HomologicalComplex.opFunctor C (c r)).map (φ.hom r hr).op))

/-- Unop full transport detects the same invertibility through
the unop-complex equivalences and the pagewise criterion. -/
theorem isIso_unopMap_iff {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) :
    IsIso (unopMap φ) ↔ IsIso φ := by
  constructor
  · intro h
    letI := h
    apply (isIso_iff_isIso_hom φ).2
    intro r hr
    let P := pageFunctor C (fun s => (c s).symm) r₀ r hr
    letI : IsIso ((HomologicalComplex.unopFunctor C (c r)).map (φ.hom r hr).op) :=
      inferInstanceAs (IsIso (P.map (unopMap φ)))
    letI : IsIso (φ.hom r hr).op :=
      isIso_of_reflects_iso (φ.hom r hr).op (HomologicalComplex.unopFunctor C (c r))
    exact isIso_of_op (φ.hom r hr)
  · intro h
    letI := h
    apply (isIso_iff_isIso_hom (unopMap φ)).2
    intro r hr
    letI : IsIso (φ.hom r hr) :=
      inferInstanceAs (IsIso ((pageFunctor Cᵒᵖ c r₀ r hr).map φ))
    exact inferInstanceAs (IsIso
      ((HomologicalComplex.unopFunctor C (c r)).map (φ.hom r hr).op))

end CategoryTheory.SpectralSequence
