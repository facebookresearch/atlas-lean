/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Terms

/-!
# Strict maps of homotopy cofibers for any complex shape

A strictly commuting square of complexes induces a block map on their
native homotopy cofibers. At an index with an outgoing relation, its two
blocks are the source map at the next index and the target map at the
current index. At an index without an outgoing relation only the target
block is present. The construction needs no predecessor at the index.

The cofiber objects and their signed differentials are those of the native
owner. Only the strict-square maps are defined here. The category-object,
morphism, and indexing universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The strict-square block map on a native cofiber term. -/
private def mapArrowHomX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    (homotopyCofiber φ).X i ⟶ (homotopyCofiber ψ).X i :=
  Terms.mapX φ ψ a.left a.right (fun _ _ _ => 0) i

@[reassoc (attr := simp)]
private theorem mapArrowHomX_fstX (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hij : c.Rel i j) :
    mapArrowHomX a i ≫ fstX ψ i j hij = fstX φ i j hij ≫ a.left.f j := by
  exact Terms.mapX_fstX φ ψ a.left a.right (fun _ _ _ => 0) i j hij

@[reassoc (attr := simp)]
private theorem mapArrowHomX_sndX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    mapArrowHomX a i ≫ sndX ψ i = sndX φ i ≫ a.right.f i := by
  by_cases hi : c.Rel i (c.next i)
  · simpa only [mapArrowHomX, comp_zero, zero_add] using
      Terms.mapX_sndX φ ψ a.left a.right (fun _ _ _ => 0) i (c.next i) hi
  · simp [mapArrowHomX, Terms.mapX_of_not_rel φ ψ a.left a.right (fun _ _ _ => 0) i hi,
      sndX, hi, Category.assoc]

@[reassoc (attr := simp)]
private theorem inlX_mapArrowHomX (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ mapArrowHomX a j =
      a.left.f i ≫ inlX ψ i j hji := by
  simpa only [mapArrowHomX, zero_comp, add_zero] using
    Terms.inlX_mapX φ ψ a.left a.right (fun _ _ _ => 0) i j hji

@[reassoc (attr := simp)]
private theorem inrX_mapArrowHomX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    inrX φ i ≫ mapArrowHomX a i = a.right.f i ≫ inrX ψ i := by
  exact Terms.inrX_mapX φ ψ a.left a.right (fun _ _ _ => 0) i

/-- The block maps commute with the actual signed cofiber differentials. -/
private theorem mapArrowHomX_comm (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hij : c.Rel i j) :
    mapArrowHomX a i ≫ d ψ i j = d φ i j ≫ mapArrowHomX a j := by
  have hw : a.left.f j ≫ ψ.f j = φ.f j ≫ a.right.f j := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom a.w j
  have hs : mapArrowHomX a i ≫ d ψ i j ≫ sndX ψ j =
      d φ i j ≫ mapArrowHomX a j ≫ sndX ψ j := by
    simp only [Category.assoc, mapArrowHomX_sndX, d_sndX,
      d_sndX_assoc, Preadditive.comp_add, Preadditive.add_comp,
      mapArrowHomX_fstX_assoc, mapArrowHomX_sndX_assoc]
    rw [hw, a.right.comm i j]
  by_cases hj : c.Rel j (c.next j)
  · apply ext_to_X ψ j (c.next j) hj
    · simpa only [Category.assoc, d_fstX, d_fstX_assoc,
        mapArrowHomX_fstX, mapArrowHomX_fstX_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp] using
        congrArg (fun z => -(fstX φ i j hij ≫ z))
          (a.left.comm j (c.next j))
    · exact hs
  · exact ext_to_X' ψ j hj hs

/-- The native cofiber map of any strict arrow square, for an arbitrary
complex shape and without a predecessor hypothesis. -/
def mapArrowHomAnyShape (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homotopyCofiber φ ⟶ homotopyCofiber ψ where
  f i := mapArrowHomX a i
  comm' i j hij := mapArrowHomX_comm a i j hij

private theorem mapArrowHomAnyShape_f (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    (mapArrowHomAnyShape a).f i = mapArrowHomX a i := rfl

/-- On a term with an outgoing relation, the strict map is the native
biproduct block map through the actual cofiber charts. -/
theorem mapArrowHomAnyShape_f_of_rel (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hij : c.Rel i j) :
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i j hij
    haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ i j hij
    (mapArrowHomAnyShape a).f i =
      (XIsoBiprod φ i j hij).hom ≫ biprod.map (a.left.f j) (a.right.f i) ≫
        (XIsoBiprod ψ i j hij).inv := by
  obtain rfl := c.next_eq' hij
  simp only [mapArrowHomAnyShape_f, mapArrowHomX, Terms.mapX, dif_pos hij,
    comp_zero, zero_comp, add_zero]

/-- At an index without an outgoing relation, the strict map is exactly
the target map through the native term charts. -/
theorem mapArrowHomAnyShape_f_of_not_rel (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    (mapArrowHomAnyShape a).f i =
      (XIso φ i hi).hom ≫ a.right.f i ≫ (XIso ψ i hi).inv := by
  exact Terms.mapX_of_not_rel φ ψ a.left a.right (fun _ _ _ => 0) i hi

@[reassoc (attr := simp)]
theorem mapArrowHomAnyShape_f_fstX (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hij : c.Rel i j) :
    (mapArrowHomAnyShape a).f i ≫ fstX ψ i j hij =
      fstX φ i j hij ≫ a.left.f j := mapArrowHomX_fstX a i j hij

@[reassoc (attr := simp)]
theorem mapArrowHomAnyShape_f_sndX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    (mapArrowHomAnyShape a).f i ≫ sndX ψ i =
      sndX φ i ≫ a.right.f i := mapArrowHomX_sndX a i

@[reassoc (attr := simp)]
theorem inlX_mapArrowHomAnyShape (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (mapArrowHomAnyShape a).f j =
      a.left.f i ≫ inlX ψ i j hji := inlX_mapArrowHomX a i j hji

@[reassoc (attr := simp)]
theorem inrX_mapArrowHomAnyShape (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ι) :
    inrX φ i ≫ (mapArrowHomAnyShape a).f i =
      a.right.f i ≫ inrX ψ i := inrX_mapArrowHomX a i

/-- The complete target inclusion is natural for arbitrary complex shapes. -/
@[reassoc (attr := simp)]
theorem inr_mapArrowHomAnyShape (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    inr φ ≫ mapArrowHomAnyShape a = a.right ≫ inr ψ := by
  ext i
  exact inrX_mapArrowHomAnyShape a i

/-- The general strict map agrees with the established predecessor map
whenever that native API is defined. -/
theorem mapArrowHomAnyShape_eq_mapArrowHom
    (hc : ∀ j, ∃ i, c.Rel i j) (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapArrowHomAnyShape a = mapArrowHom φ ψ hc a := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (c.next i) i hi
    · rw [inlX_mapArrowHomAnyShape, inlX_mapArrowHom hc a]
    · rw [inrX_mapArrowHomAnyShape, inrX_mapArrowHom hc a]
  · apply ext_from_X' φ i hi
    rw [inrX_mapArrowHomAnyShape, inrX_mapArrowHom hc a]

end HomologicalComplex.homotopyCofiber
