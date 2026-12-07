/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberSquare
public import MathlibExt.Algebra.Homology.MappingCylinder
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel

/-!
# Mapping-cylinder maps of squares with a chosen homotopy

The defining cylinder arrow is `(id,-f)`, so the commutativity homotopy enters
the shifted-source column with a minus sign. The endpoint maps are strictly
natural, and the deformation retraction gives projection naturality up to homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace HomologicalComplex.HomotopySquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L K' L' K'' L'' : HomologicalComplex C c}
  {f : K ⟶ L} {g : K' ⟶ L'} {k : K'' ⟶ L''}

lemma cylinderArrow_left (s : HomotopySquare f g) :
    mappingCylinder.arrow f ≫ biprod.map s.left s.right =
      s.left ≫ biprod.inl - (f ≫ s.right) ≫ biprod.inr := by
  simp [mappingCylinder.arrow_eq, Preadditive.sub_comp, Category.assoc]

lemma cylinderArrow_right (s : HomotopySquare f g) :
    s.left ≫ mappingCylinder.arrow g =
      s.left ≫ biprod.inl - (s.left ≫ g) ≫ biprod.inr := by
  simp [mappingCylinder.arrow_eq, Preadditive.comp_sub, Category.assoc]

/-- The square of defining cylinder arrows uses the negative commutativity homotopy. -/
def cylinderArrowWitness (s : HomotopySquare f g) :
    Homotopy (mappingCylinder.arrow f ≫ biprod.map s.left s.right)
      (s.left ≫ mappingCylinder.arrow g) :=
  (Homotopy.ofEq (cylinderArrow_left s)).trans
    ((Homotopy.ofEq (by simp [sub_eq_add_neg])).trans
      (((Homotopy.refl (s.left ≫ biprod.inl)).add
        ((s.witness.compRight biprod.inr).smul (-1 : ℤ))).trans
          ((Homotopy.ofEq (by simp [sub_eq_add_neg])).trans
            (Homotopy.ofEq (cylinderArrow_right s).symm))))

@[simp]
theorem cylinderArrowWitness_hom (s : HomotopySquare f g) (i j : ι) :
    (cylinderArrowWitness s).hom i j =
      -(s.witness.hom i j ≫ (biprod.inr : L' ⟶ K' ⊞ L').f j) := by
  simp [cylinderArrowWitness, Homotopy.ofEq, Homotopy.refl, Homotopy.trans,
    Homotopy.add, Homotopy.smul, Homotopy.compRight]

/-- The homotopy square between the defining cylinder arrows. -/
def cylinderArrowSquare (s : HomotopySquare f g) :
    HomotopySquare (mappingCylinder.arrow f) (mappingCylinder.arrow g) :=
  ⟨s.left, biprod.map s.left s.right, cylinderArrowWitness s⟩

/-- The cylinder map induced by the homotopy square of defining arrows. -/
def cylinderMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    mappingCylinder f ⟶ mappingCylinder g :=
  cofiberMap (cylinderArrowSquare s) hc

/-- The source endpoint retains its supplied side map. -/
@[reassoc (attr := simp)]
theorem source_cylinderMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    mappingCylinder.source f ≫ cylinderMap s hc = s.left ≫ mappingCylinder.source g := by
  simp [mappingCylinder.source, cylinderMap, cylinderArrowSquare, Category.assoc]

/-- The target endpoint retains its supplied side map. -/
@[reassoc (attr := simp)]
theorem target_cylinderMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    mappingCylinder.target f ≫ cylinderMap s hc = s.right ≫ mappingCylinder.target g := by
  simp [mappingCylinder.target, cylinderMap, cylinderArrowSquare, Category.assoc]

/-- The shifted-source column has the negative commutativity homotopy as its correction. -/
@[reassoc]
theorem inlX_cylinderMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j)
    (i j : ι) (hji : c.Rel j i) :
    mappingCylinder.inlX f i j hji ≫ (cylinderMap s hc).f j =
      s.left.f i ≫ mappingCylinder.inlX g i j hji -
        s.witness.hom i j ≫ (mappingCylinder.target g).f j := by
  have h := inlX_cofiberMap (cylinderArrowSquare s) hc i j hji
  simpa only [cylinderMap, cylinderArrowSquare, cylinderArrowWitness_hom,
    mappingCylinder.inlX, mappingCylinder.target, HomologicalComplex.comp_f,
    homotopyCofiber.inr_f, Preadditive.neg_comp, Category.assoc, sub_eq_add_neg] using h

/-- Composition retains the chosen composite homotopy of the original squares. -/
theorem cylinderMap_comp (s : HomotopySquare f g) (t : HomotopySquare g k)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    cylinderMap (comp s t) hc = cylinderMap s hc ≫ cylinderMap t hc := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X (mappingCylinder.arrow f) (c.next i) i hi
    · simp [cylinderMap, cylinderArrowSquare, cylinderArrowWitness_hom,
        comp_witness_hom, Category.assoc, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg] <;> abel
    · simp [cylinderMap, cylinderArrowSquare, Category.assoc,
        ← HomologicalComplex.comp_f, biprod.map_comp]
  · apply homotopyCofiber.ext_from_X' (mappingCylinder.arrow f) i hi
    simp [cylinderMap, cylinderArrowSquare, Category.assoc,
      ← HomologicalComplex.comp_f, biprod.map_comp]

@[simp]
theorem cylinderMap_id (f : K ⟶ L) (hc : ∀ j, ∃ i, c.Rel i j) :
    cylinderMap (id f) hc = 𝟙 (mappingCylinder f) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X (mappingCylinder.arrow f) (c.next i) i hi <;>
      simp [cylinderMap, cylinderArrowSquare, cylinderArrowWitness_hom, id, ofComm,
        Homotopy.ofEq, Category.assoc]
  · apply homotopyCofiber.ext_from_X' (mappingCylinder.arrow f) i hi
    simp [cylinderMap, cylinderArrowSquare, id, ofComm, Category.assoc]

/-- The cylinder deformation retraction gives projection naturality up to homotopy. -/
def cylinderProjectionHomotopy (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (cylinderMap s hc ≫ mappingCylinder.projection g)
      (mappingCylinder.projection f ≫ s.right) :=
  (Homotopy.ofEq (Category.id_comp _).symm).trans
    (((mappingCylinder.projectionCompTargetHomotopy f hc).compRight
      (cylinderMap s hc ≫ mappingCylinder.projection g)).symm.trans
        (Homotopy.ofEq (by
          simp only [Category.assoc, target_cylinderMap_assoc,
            mappingCylinder.target_projection, Category.comp_id])))

/-- The projection square commutes after taking homology. -/
theorem cylinderProjection_homologyMap (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι)
    [(mappingCylinder f).HasHomology i] [(mappingCylinder g).HasHomology i]
    [L.HasHomology i] [L'.HasHomology i] :
    homologyMap (cylinderMap s hc) i ≫ homologyMap (mappingCylinder.projection g) i =
      homologyMap (mappingCylinder.projection f) i ≫ homologyMap s.right i := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    (cylinderProjectionHomotopy s hc).homologyMap_eq i

/-- A strictly commutative square gives the usual cylinder map. -/
theorem cylinderMap_ofComm (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    cylinderMap (ofComm a b w) hc =
      mappingCylinder.map f g hc (Arrow.homMk' a b w) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X (mappingCylinder.arrow f) (c.next i) i hi <;>
      simp [cylinderMap, cylinderArrowSquare, cylinderArrowWitness_hom, ofComm,
        mappingCylinder.map, mappingCylinder.arrowMap, Homotopy.ofEq, Category.assoc]
  · apply homotopyCofiber.ext_from_X' (mappingCylinder.arrow f) i hi
    simp [cylinderMap, cylinderArrowSquare, ofComm,
      mappingCylinder.map, mappingCylinder.arrowMap, Category.assoc]

end HomologicalComplex.HomotopySquare
