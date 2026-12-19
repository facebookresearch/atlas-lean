/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber

/-!
# Term matrices for maps of native cofibers

The source and target blocks, together with a related-index off-diagonal
component, define a map of native cofiber terms. Strict squares use the
zero off-diagonal component; homotopy squares use the given homotopy.
This module records the component equations through the existing native
cofiber identifications.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.Terms

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} (φ : F ⟶ G) (ψ : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  (a : F ⟶ F') (b : G ⟶ G')
  (h : ∀ i j, c.Rel j i → (F.X i ⟶ G'.X j))

/-- The native source/target blocks with the supplied off-diagonal component. -/
def mapX (i : ι) : (homotopyCofiber φ).X i ⟶ (homotopyCofiber ψ).X i :=
  if hi : c.Rel i (c.next i) then
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hi
    haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ i (c.next i) hi
    (XIsoBiprod φ i (c.next i) hi).hom ≫
      (biprod.map (a.f (c.next i)) (b.f i) +
        biprod.fst ≫ h (c.next i) i hi ≫ biprod.inr) ≫
      (XIsoBiprod ψ i (c.next i) hi).inv
  else
    (XIso φ i hi).hom ≫ b.f i ≫ (XIso ψ i hi).inv

@[reassoc (attr := simp)]
theorem mapX_fstX (i j : ι) (hij : c.Rel i j) :
    mapX φ ψ a b h i ≫ fstX ψ i j hij = fstX φ i j hij ≫ a.f j := by
  obtain rfl := c.next_eq' hij
  haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hij
  haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ i (c.next i) hij
  simp [mapX, fstX, hij, Category.assoc, Preadditive.add_comp]

@[reassoc (attr := simp)]
theorem mapX_sndX (i j : ι) (hij : c.Rel i j) :
    mapX φ ψ a b h i ≫ sndX ψ i =
      fstX φ i j hij ≫ h j i hij + sndX φ i ≫ b.f i := by
  obtain rfl := c.next_eq' hij
  haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hij
  haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ i (c.next i) hij
  simp [mapX, fstX, sndX, hij, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, add_comm]

@[reassoc (attr := simp)]
theorem inlX_mapX (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ mapX φ ψ a b h j =
      a.f i ≫ inlX ψ i j hji + h i j hji ≫ inrX ψ j := by
  obtain rfl := c.next_eq' hji
  haveI := HasHomotopyCofiber.hasBinaryBiproduct φ j (c.next j) hji
  haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ j (c.next j) hji
  simp [mapX, inlX, inrX, hji, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]

@[reassoc (attr := simp)]
theorem inrX_mapX (i : ι) :
    inrX φ i ≫ mapX φ ψ a b h i = b.f i ≫ inrX ψ i := by
  by_cases hi : c.Rel i (c.next i)
  · haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hi
    haveI := HasHomotopyCofiber.hasBinaryBiproduct ψ i (c.next i) hi
    simp [mapX, inrX, hi, Category.assoc, Preadditive.comp_add]
  · simp [mapX, inrX, hi, Category.assoc]

theorem mapX_of_not_rel (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    mapX φ ψ a b h i = (XIso φ i hi).hom ≫ b.f i ≫ (XIso ψ i hi).inv := by
  simp only [mapX, dif_neg hi]

end HomologicalComplex.homotopyCofiber.Terms
