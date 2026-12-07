/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Squares of complexes with a chosen homotopy

A square consists of its two vertical maps and a homotopy from the top-right
composite to the bottom-left composite. The composite witness is the sum of
the two whiskered homotopies, with components given explicitly below.
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u w v' u'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}

/-- A square of complexes together with a chosen commutativity homotopy. -/
structure HomotopySquare {K L K' L' : HomologicalComplex C c}
    (f : K ⟶ L) (g : K' ⟶ L') where
  left : K ⟶ K'
  right : L ⟶ L'
  witness : Homotopy (f ≫ right) (left ≫ g)

namespace HomotopySquare

variable {K L K' L' K'' L'' : HomologicalComplex C c}
  {f : K ⟶ L} {g : K' ⟶ L'} {k : K'' ⟶ L''}

/-- The square obtained from a strict commutativity equation. -/
def ofComm (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g) :
    HomotopySquare f g :=
  ⟨a, b, Homotopy.ofEq w⟩

/-- The identity square carries the zero homotopy. -/
def id (f : K ⟶ L) : HomotopySquare f f :=
  ofComm (𝟙 K) (𝟙 L) (by simp)

/-- The composite witness obtained by whiskering the two commutativity homotopies. -/
def compWitness (s : HomotopySquare f g) (t : HomotopySquare g k) :
    Homotopy (f ≫ (s.right ≫ t.right)) ((s.left ≫ t.left) ≫ k) :=
  (Homotopy.ofEq (Category.assoc f s.right t.right).symm).trans
    ((s.witness.compRight t.right).trans
      ((Homotopy.ofEq (Category.assoc s.left g t.right)).trans
        ((t.witness.compLeft s.left).trans
          (Homotopy.ofEq (Category.assoc s.left t.left k).symm))))

/-- Composition of explicit homotopy-commutative squares. -/
def comp (s : HomotopySquare f g) (t : HomotopySquare g k) :
    HomotopySquare f k :=
  ⟨s.left ≫ t.left, s.right ≫ t.right, compWitness s t⟩

@[simp]
theorem comp_left (s : HomotopySquare f g) (t : HomotopySquare g k) :
    (comp s t).left = s.left ≫ t.left := rfl

@[simp]
theorem comp_right (s : HomotopySquare f g) (t : HomotopySquare g k) :
    (comp s t).right = s.right ≫ t.right := rfl

/-- The components of the composite witness are the sum of the whiskered components. -/
@[simp]
theorem comp_witness_hom (s : HomotopySquare f g) (t : HomotopySquare g k) (i j : ι) :
    (comp s t).witness.hom i j =
      s.witness.hom i j ≫ t.right.f j + s.left.f i ≫ t.witness.hom i j := by
  simp [comp, compWitness, Homotopy.ofEq, Homotopy.trans,
    Homotopy.compRight, Homotopy.compLeft]

/-- Apply an additive coefficient functor to the square and its chosen homotopy. -/
def mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (s : HomotopySquare f g) :
    HomotopySquare ((F.mapHomologicalComplex c).map f)
      ((F.mapHomologicalComplex c).map g) where
  left := (F.mapHomologicalComplex c).map s.left
  right := (F.mapHomologicalComplex c).map s.right
  witness :=
    (Homotopy.ofEq ((F.mapHomologicalComplex c).map_comp f s.right).symm).trans
      ((F.mapHomotopy s.witness).trans
        (Homotopy.ofEq ((F.mapHomologicalComplex c).map_comp s.left g)))

@[simp]
theorem mapCoefficients_left {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (s : HomotopySquare f g) :
    (mapCoefficients F s).left = (F.mapHomologicalComplex c).map s.left := rfl

@[simp]
theorem mapCoefficients_right {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (s : HomotopySquare f g) :
    (mapCoefficients F s).right = (F.mapHomologicalComplex c).map s.right := rfl

@[simp]
theorem mapCoefficients_witness_hom {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (s : HomotopySquare f g) (i j : ι) :
    (mapCoefficients F s).witness.hom i j = F.map (s.witness.hom i j) := by
  simp [mapCoefficients, Homotopy.ofEq, Homotopy.trans, Functor.mapHomotopy]

/-- Reassociation in a triple composite preserves its witness component. -/
theorem comp_witness_assoc (s : HomotopySquare f g) (t : HomotopySquare g k)
    {K₄ L₄ : HomologicalComplex C c} {l : K₄ ⟶ L₄}
    (r : HomotopySquare k l) (i j : ι) :
    (comp (comp s t) r).witness.hom i j =
      (comp s (comp t r)).witness.hom i j := by
  simp only [comp_witness_hom, comp_left, comp_right, HomologicalComplex.comp_f,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_assoc]

/-- Composition with the identity square preserves the witness components. -/
@[simp]
theorem id_comp_witness_hom (s : HomotopySquare f g) (i j : ι) :
    (comp (id f) s).witness.hom i j = s.witness.hom i j := by
  simp [comp_witness_hom, id, ofComm, Homotopy.ofEq]

@[simp]
theorem comp_id_witness_hom (s : HomotopySquare f g) (i j : ι) :
    (comp s (id g)).witness.hom i j = s.witness.hom i j := by
  simp [comp_witness_hom, id, ofComm, Homotopy.ofEq]

/-- Add the side maps and the commutativity homotopies of two squares. -/
def add (s t : HomotopySquare f g) : HomotopySquare f g where
  left := s.left + t.left
  right := s.right + t.right
  witness :=
    (Homotopy.ofEq (Preadditive.comp_add f s.right t.right)).trans
      ((s.witness.add t.witness).trans
        (Homotopy.ofEq (Preadditive.add_comp s.left t.left g).symm))

@[simp]
theorem add_left (s t : HomotopySquare f g) : (add s t).left = s.left + t.left := rfl

@[simp]
theorem add_right (s t : HomotopySquare f g) : (add s t).right = s.right + t.right := rfl

@[simp]
theorem add_witness_hom (s t : HomotopySquare f g) (i j : ι) :
    (add s t).witness.hom i j = s.witness.hom i j + t.witness.hom i j := by
  simp [add, Homotopy.ofEq, Homotopy.trans, Homotopy.add]

/-- Multiply the side maps and the commutativity homotopy by an integer. -/
def zsmul (n : ℤ) (s : HomotopySquare f g) : HomotopySquare f g where
  left := n • s.left
  right := n • s.right
  witness :=
    (Homotopy.ofEq (Preadditive.comp_zsmul f s.right n)).trans
      ((s.witness.smul n).trans
        (Homotopy.ofEq (Preadditive.zsmul_comp s.left g n).symm))

@[simp]
theorem zsmul_left (n : ℤ) (s : HomotopySquare f g) : (zsmul n s).left = n • s.left := rfl

@[simp]
theorem zsmul_right (n : ℤ) (s : HomotopySquare f g) : (zsmul n s).right = n • s.right := rfl

@[simp]
theorem zsmul_witness_hom (n : ℤ) (s : HomotopySquare f g) (i j : ι) :
    (zsmul n s).witness.hom i j = n • s.witness.hom i j := by
  simp [zsmul, Homotopy.ofEq, Homotopy.trans, Homotopy.smul]

/-- Add a closed homotopy to the witness without changing the side maps. -/
def addClosedWitness (s : HomotopySquare f g) (z : Homotopy (0 : K ⟶ L') 0) :
    HomotopySquare f g where
  left := s.left
  right := s.right
  witness :=
    (Homotopy.ofEq (add_zero (f ≫ s.right)).symm).trans
      ((s.witness.add z).trans (Homotopy.ofEq (add_zero (s.left ≫ g))))

@[simp]
theorem addClosedWitness_left (s : HomotopySquare f g) (z : Homotopy (0 : K ⟶ L') 0) :
    (addClosedWitness s z).left = s.left := rfl

@[simp]
theorem addClosedWitness_right (s : HomotopySquare f g) (z : Homotopy (0 : K ⟶ L') 0) :
    (addClosedWitness s z).right = s.right := rfl

@[simp]
theorem addClosedWitness_hom (s : HomotopySquare f g) (z : Homotopy (0 : K ⟶ L') 0)
    (i j : ι) : (addClosedWitness s z).witness.hom i j = s.witness.hom i j + z.hom i j := by
  simp [addClosedWitness, Homotopy.ofEq, Homotopy.trans, Homotopy.add]

end HomotopySquare
end HomologicalComplex
