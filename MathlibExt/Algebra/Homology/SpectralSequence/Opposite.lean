/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.SpectralSequence.FaithfulReflection

/-!
# Opposite full spectral sequences

Opposite pages reverse the complex shape without changing the page or object
index. The successor comparison is the canonical opposite-homology comparison
followed by the opposite of the inverse successor isomorphism.
Full morphisms reverse direction and retain the resulting homology square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uK

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}

namespace HomologicalComplex

/-- The canonical unop homology comparison is natural for the actual
unop complex map, with the morphism direction reversed. -/
theorem homologyUnop_hom_naturality {a : ComplexShape K}
    {X Y : HomologicalComplex Cᵒᵖ a} (φ : X ⟶ Y) (i : K) :
    homologyMap ((unopFunctor C a).map φ.op) i ≫ (X.homologyUnop i).hom =
      (Y.homologyUnop i).hom ≫ (homologyMap φ i).unop := by
  let ψ := (unopFunctor C a).map φ.op
  have h := homologyOp_hom_naturality ψ i
  have hφ : (opFunctor C a.symm).map ψ.op = φ := by
    apply Hom.ext
    funext j
    exact Quiver.Hom.op_unop (φ.f j)
  rw [hφ] at h
  have hu := congrArg Quiver.Hom.unop h
  simpa only [homologyUnop, Iso.unop_hom, unop_comp, Quiver.Hom.unop_op] using hu.symm

end HomologicalComplex

namespace CategoryTheory.SpectralSequence

/-- Reverse the page complexes and use the canonical opposite
homology comparison and inverse successor maps, keeping the indices. -/
protected def op (X : SpectralSequence C c r₀) :
    SpectralSequence Cᵒᵖ (fun r => (c r).symm) r₀ where
  page r hr := (X.page r hr).op
  iso r r' i hrr' hr :=
    (X.page r hr).homologyOp i ≪≫ (X.iso r r' i hrr' hr).symm.op

/-- Reverse a sequence of opposite-category page complexes, using the
canonical unop homology comparison and the inverse successor maps. -/
protected def unop (X : SpectralSequence Cᵒᵖ c r₀) :
    SpectralSequence C (fun r => (c r).symm) r₀ where
  page r hr := (X.page r hr).unop
  iso r r' i hrr' hr :=
    (X.page r hr).homologyUnop i ≪≫ (X.iso r r' i hrr' hr).symm.unop

/-- The opposite page is precisely the opposite complex. -/
@[simp]
theorem op_page (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    X.op.page r hr = (X.page r hr).op := rfl

/-- An opposite page differential is the opposite differential
with its source and target indices interchanged. -/
@[simp]
theorem op_page_d (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) (i j : K) :
    (X.op.page r hr).d i j = ((X.page r hr).d j i).op := rfl

/-- The opposite successor isomorphism uses the inverse successor
through the opposite-homology comparison. -/
@[simp]
theorem op_iso (X : SpectralSequence C c r₀) (r r' : ℤ) (i : K)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    X.op.iso r r' i hrr' hr =
      (X.page r hr).homologyOp i ≪≫ (X.iso r r' i hrr' hr).symm.op := rfl

/-- The unop page is the unop complex at the same page. -/
@[simp]
theorem unop_page (X : SpectralSequence Cᵒᵖ c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    X.unop.page r hr = (X.page r hr).unop := rfl

/-- An unop page differential interchanges the differential indices. -/
@[simp]
theorem unop_page_d (X : SpectralSequence Cᵒᵖ c r₀) (r : ℤ) (hr : r₀ ≤ r) (i j : K) :
    (X.unop.page r hr).d i j = ((X.page r hr).d j i).unop := rfl

/-- The unop successor comparison uses the inverse successor map. -/
@[simp]
theorem unop_iso (X : SpectralSequence Cᵒᵖ c r₀) (r r' : ℤ) (i : K)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    X.unop.iso r r' i hrr' hr =
      (X.page r hr).homologyUnop i ≪≫ (X.iso r r' i hrr' hr).symm.unop := rfl

private theorem inverse_successor_square {X Y : SpectralSequence C c r₀}
    (φ : X ⟶ Y) (r r' : ℤ) (i : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (X.iso r r' i hrr' hr).inv ≫ HomologicalComplex.homologyMap (φ.hom r hr) i =
      (φ.hom r' (by omega)).f i ≫ (Y.iso r r' i hrr' hr).inv := by
  have h := congrArg
    (fun f => (X.iso r r' i hrr' hr).inv ≫ f ≫ (Y.iso r r' i hrr' hr).inv)
    (φ.comm r r' i hrr' hr)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc] using h

/-- Opposite full morphisms use the opposite complex map on every
page; the successor equation is the opposite of the inverse square. -/
def opMap {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) : Y.op ⟶ X.op where
  hom r hr := (HomologicalComplex.opFunctor C (c r)).map (φ.hom r hr).op
  comm r r' i hrr' hr := by
    change HomologicalComplex.homologyMap
        ((HomologicalComplex.opFunctor C (c r)).map (φ.hom r hr).op) i ≫
          ((X.page r hr).homologyOp i).hom ≫ (X.iso r r' i hrr' hr).inv.op =
      (((Y.page r hr).homologyOp i).hom ≫ (Y.iso r r' i hrr' hr).inv.op) ≫
        ((φ.hom r' (by omega)).f i).op
    simp only [Category.assoc]
    rw [← Category.assoc, HomologicalComplex.homologyOp_hom_naturality, Category.assoc]
    have h := congrArg Quiver.Hom.op (inverse_successor_square φ r r' i hrr' hr)
    have hh : (HomologicalComplex.homologyMap (φ.hom r hr) i).op ≫
        (X.iso r r' i hrr' hr).inv.op =
      (Y.iso r r' i hrr' hr).inv.op ≫ ((φ.hom r' (by omega)).f i).op := by
      simpa only [op_comp] using h
    exact congrArg (fun f => ((Y.page r hr).homologyOp i).hom ≫ f) hh

/-- Unop full morphisms use the unop complex maps and the unop
inverse successor square. -/
def unopMap {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) : Y.unop ⟶ X.unop where
  hom r hr := (HomologicalComplex.unopFunctor C (c r)).map (φ.hom r hr).op
  comm r r' i hrr' hr := by
    change HomologicalComplex.homologyMap
        ((HomologicalComplex.unopFunctor C (c r)).map (φ.hom r hr).op) i ≫
          ((X.page r hr).homologyUnop i).hom ≫ (X.iso r r' i hrr' hr).inv.unop =
      (((Y.page r hr).homologyUnop i).hom ≫ (Y.iso r r' i hrr' hr).inv.unop) ≫
        ((φ.hom r' (by omega)).f i).unop
    simp only [Category.assoc]
    rw [← Category.assoc, HomologicalComplex.homologyUnop_hom_naturality, Category.assoc]
    have h := congrArg Quiver.Hom.unop (inverse_successor_square φ r r' i hrr' hr)
    have hh : (HomologicalComplex.homologyMap (φ.hom r hr) i).unop ≫
        (X.iso r r' i hrr' hr).inv.unop =
      (Y.iso r r' i hrr' hr).inv.unop ≫ ((φ.hom r' (by omega)).f i).unop := by
      simpa only [unop_comp] using h
    exact congrArg (fun f => ((Y.page r hr).homologyUnop i).hom ≫ f) hh

/-- Each opposite full-map component is the opposite component. -/
@[simp]
theorem opMap_hom_f {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y)
    (r : ℤ) (hr : r₀ ≤ r) (i : K) :
    ((opMap φ).hom r hr).f i = ((φ.hom r hr).f i).op := rfl

/-- Each unop full-map component is the unop component. -/
@[simp]
theorem unopMap_hom_f {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y)
    (r : ℤ) (hr : r₀ ≤ r) (i : K) :
    ((unopMap φ).hom r hr).f i = ((φ.hom r hr).f i).unop := rfl

/-- Taking opposites preserves full identity morphisms. -/
@[simp]
theorem opMap_id (X : SpectralSequence C c r₀) : opMap (𝟙 X) = 𝟙 X.op := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  exact op_id _

/-- Opposite full maps reverse the order of composition. -/
@[simp]
theorem opMap_comp {X Y Z : SpectralSequence C c r₀} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    opMap (φ ≫ ψ) = opMap ψ ≫ opMap φ := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  exact op_comp _ _

/-- Taking unop preserves full identity morphisms. -/
@[simp]
theorem unopMap_id (X : SpectralSequence Cᵒᵖ c r₀) : unopMap (𝟙 X) = 𝟙 X.unop := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  exact unop_id _

/-- Unop full maps reverse the order of composition. -/
@[simp]
theorem unopMap_comp {X Y Z : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    unopMap (φ ≫ ψ) = unopMap ψ ≫ unopMap φ := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext i
  exact unop_comp _ _

/-- Opposite full spectral sequences form a functor from the opposite
category of the sequences. -/
def opFunctor : (SpectralSequence C c r₀)ᵒᵖ ⥤
    SpectralSequence Cᵒᵖ (fun r => (c r).symm) r₀ where
  obj X := (Opposite.unop X).op
  map φ := opMap φ.unop
  map_id X := by simpa only [unop_id] using opMap_id (Opposite.unop X)
  map_comp φ ψ := opMap_comp ψ.unop φ.unop

/-- Unop full spectral sequences form the corresponding functor from
the opposite category of opposite-coefficient sequences. -/
def unopFunctor : (SpectralSequence Cᵒᵖ c r₀)ᵒᵖ ⥤
    SpectralSequence C (fun r => (c r).symm) r₀ where
  obj X := (Opposite.unop X).unop
  map φ := unopMap φ.unop
  map_id X := by simpa only [unop_id] using unopMap_id (Opposite.unop X)
  map_comp φ ψ := unopMap_comp ψ.unop φ.unop

/-- Reversing a cohomological page with differential displacement
`(r,1-r)` gives displacement `(-r,r-1)` at the same page number. -/
theorem opposite_cohomological_rel (r p q p' q' : ℤ) :
    ((ComplexShape.up' (r, 1 - r)).symm).Rel (p, q) (p', q') ↔
      p' = p - r ∧ q' = q + r - 1 := by
  change (p' + r, q' + (1 - r)) = (p, q) ↔ _
  rw [Prod.mk.injEq]
  omega

end CategoryTheory.SpectralSequence
