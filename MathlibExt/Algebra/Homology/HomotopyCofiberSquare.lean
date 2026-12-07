/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopySquare
public import Mathlib.Algebra.Homology.HomotopyCofiber
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel

/-!
# Homotopy-cofiber maps from squares with a chosen homotopy

A chosen commutativity homotopy defines a map of homotopy cofibers via `desc`.
Its matrix in the shifted-source and target coordinates is `(a, 0; h, b)`.
The construction requires a predecessor in each degree and respects composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w v' u'

namespace HomologicalComplex.HomotopySquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L K' L' K'' L'' : HomologicalComplex C c}
  {f : K ⟶ L} {g : K' ⟶ L'} {k : K'' ⟶ L''}

/-- The null homotopy defining the map of homotopy cofibers via `desc`. -/
def cofiberNullHomotopy (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (f ≫ (s.right ≫ homotopyCofiber.inr g)) 0 :=
  (Homotopy.ofEq (Category.assoc f s.right (homotopyCofiber.inr g)).symm).trans
    ((s.witness.compRight (homotopyCofiber.inr g)).trans
      ((Homotopy.ofEq (Category.assoc s.left g (homotopyCofiber.inr g))).trans
        (((homotopyCofiber.inrCompHomotopy g hc).compLeft s.left).trans
          (Homotopy.ofEq (by simp)))))

@[simp]
theorem cofiberNullHomotopy_hom (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    (cofiberNullHomotopy s hc).hom i j =
      s.witness.hom i j ≫ homotopyCofiber.inrX g j +
        s.left.f i ≫ homotopyCofiber.inlX g i j hji := by
  simp [cofiberNullHomotopy, Homotopy.ofEq, Homotopy.trans,
    Homotopy.compRight, Homotopy.compLeft, homotopyCofiber.inrCompHomotopy_hom,
    homotopyCofiber.inr_f]

/-- The map of homotopy cofibers determined by the side maps and the chosen homotopy. -/
def cofiberMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiber f ⟶ homotopyCofiber g :=
  homotopyCofiber.desc f (s.right ≫ homotopyCofiber.inr g)
    (cofiberNullHomotopy s hc)

@[reassoc (attr := simp)]
theorem inr_cofiberMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiber.inr f ≫ cofiberMap s hc = s.right ≫ homotopyCofiber.inr g := by
  simp [cofiberMap]

@[reassoc (attr := simp)]
theorem inrX_cofiberMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) (i : ι) :
    homotopyCofiber.inrX f i ≫ (cofiberMap s hc).f i =
      s.right.f i ≫ homotopyCofiber.inrX g i := by
  simpa only [HomologicalComplex.comp_f, homotopyCofiber.inr_f] using
    congrArg (fun a => a.f i) (inr_cofiberMap s hc)

/-- The shifted-source column contains the chosen homotopy as its off-diagonal entry. -/
@[reassoc (attr := simp)]
theorem inlX_cofiberMap (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j)
    (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inlX f i j hji ≫ (cofiberMap s hc).f j =
      s.left.f i ≫ homotopyCofiber.inlX g i j hji +
        s.witness.hom i j ≫ homotopyCofiber.inrX g j := by
  rw [cofiberMap, homotopyCofiber.inlX_desc_f, cofiberNullHomotopy_hom]
  exact add_comm _ _

@[reassoc]
theorem inlX_cofiberMap_fstX (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inlX f i j hji ≫ (cofiberMap s hc).f j ≫
        homotopyCofiber.fstX g j i hji = s.left.f i := by
  simp [Preadditive.add_comp, Category.assoc]

/-- The witness is the shifted-source to target matrix entry. -/
@[reassoc]
theorem inlX_cofiberMap_sndX (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inlX f i j hji ≫ (cofiberMap s hc).f j ≫
        homotopyCofiber.sndX g j = s.witness.hom i j := by
  simp [Preadditive.add_comp, Category.assoc]

@[reassoc]
theorem inrX_cofiberMap_fstX (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inrX f j ≫ (cofiberMap s hc).f j ≫
        homotopyCofiber.fstX g j i hji = 0 := by simp [Category.assoc]

@[reassoc]
theorem inrX_cofiberMap_sndX (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι) :
    homotopyCofiber.inrX f i ≫ (cofiberMap s hc).f i ≫
        homotopyCofiber.sndX g i = s.right.f i := by simp [Category.assoc]

/-- Formula on a degree admitting both cofiber coordinates. -/
theorem cofiberMap_f (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j)
    (i j : ι) (hij : c.Rel i j) :
    (cofiberMap s hc).f i =
      homotopyCofiber.fstX f i j hij ≫
        (s.left.f j ≫ homotopyCofiber.inlX g j i hij +
          s.witness.hom j i ≫ homotopyCofiber.inrX g i) +
        homotopyCofiber.sndX f i ≫ s.right.f i ≫ homotopyCofiber.inrX g i := by
  rw [cofiberMap, homotopyCofiber.desc_f, cofiberNullHomotopy_hom]
  simp only [HomologicalComplex.comp_f, homotopyCofiber.inr_f, Category.assoc, add_comm]

/-- A boundary degree contains only the target coordinate. -/
theorem cofiberMap_f_of_not_rel (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    (cofiberMap s hc).f i =
      homotopyCofiber.sndX f i ≫ s.right.f i ≫ homotopyCofiber.inrX g i := by
  simp [cofiberMap, homotopyCofiber.desc_f', hi, Category.assoc]

/-- Composition retains the chosen sum of whiskered homotopies. -/
theorem cofiberMap_comp (s : HomotopySquare f g) (t : HomotopySquare g k)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    cofiberMap (comp s t) hc = cofiberMap s hc ≫ cofiberMap t hc := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X f (c.next i) i hi
    · simp only [HomologicalComplex.comp_f, inlX_cofiberMap, comp_left,
        comp_witness_hom, inlX_cofiberMap_assoc, inrX_cofiberMap,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      abel
    · simp [Category.assoc, HomologicalComplex.comp_f]
  · apply homotopyCofiber.ext_from_X' f i hi
    simp [Category.assoc, HomologicalComplex.comp_f]

@[simp]
theorem cofiberMap_id (f : K ⟶ L) (hc : ∀ j, ∃ i, c.Rel i j) :
    cofiberMap (id f) hc = 𝟙 (homotopyCofiber f) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X f (c.next i) i hi <;>
      simp [id, ofComm, Homotopy.ofEq, Category.assoc]
  · apply homotopyCofiber.ext_from_X' f i hi
    simp [id, ofComm, Homotopy.ofEq, Category.assoc]

/-- A strictly commutative square gives the usual map of homotopy cofibers. -/
theorem cofiberMap_ofComm (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    cofiberMap (ofComm a b w) hc =
      homotopyCofiber.mapArrowHom f g hc (Arrow.homMk' a b w) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X f (c.next i) i hi <;>
      simp [cofiberMap, ofComm, cofiberNullHomotopy, homotopyCofiber.mapArrowHom,
        Homotopy.ofEq, Category.assoc]
  · apply homotopyCofiber.ext_from_X' f i hi
    simp [cofiberMap, ofComm, cofiberNullHomotopy, homotopyCofiber.mapArrowHom,
      Homotopy.ofEq, Category.assoc]

/-- The cofiber comparison intertwines coefficient transport and the mapped witness. -/
theorem cofiberMap_mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    (s : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    (F.mapHomologicalComplex c).map (cofiberMap s hc) ≫
        (homotopyCofiber.mapHomologicalComplexObjIso g F).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso f F).hom ≫
        cofiberMap (mapCoefficients F s) hc := by
  apply (cancel_epi (homotopyCofiber.mapHomologicalComplexObjIso f F).inv).1
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X ((F.mapHomologicalComplex c).map f) (c.next i) i hi
    · simp [homotopyCofiber.mapHomologicalComplexObjIso,
        homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv,
        ← F.map_comp, F.map_add, Category.assoc, HomologicalComplex.comp_f]
    · simp [homotopyCofiber.mapHomologicalComplexObjIso,
        homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv,
        ← F.map_comp, Category.assoc, HomologicalComplex.comp_f]
  · apply homotopyCofiber.ext_from_X' ((F.mapHomologicalComplex c).map f) i hi
    simp [homotopyCofiber.mapHomologicalComplexObjIso,
      homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv,
      ← F.map_comp, Category.assoc, HomologicalComplex.comp_f]

/-- The cofiber map is additive in the side maps and the commutativity homotopy. -/
theorem cofiberMap_add (s t : HomotopySquare f g) (hc : ∀ j, ∃ i, c.Rel i j) :
    cofiberMap (add s t) hc = cofiberMap s hc + cofiberMap t hc := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X f (c.next i) i hi <;>
      simp [add_witness_hom, add_f_apply, Category.assoc,
        Preadditive.add_comp, Preadditive.comp_add] <;> abel
  · apply homotopyCofiber.ext_from_X' f i hi
    simp [add_f_apply, Category.assoc, Preadditive.comp_add]

/-- Integral scaling of a homotopy square scales its cofiber map by the same integer. -/
theorem cofiberMap_zsmul (n : ℤ) (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) : cofiberMap (zsmul n s) hc = n • cofiberMap s hc := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply homotopyCofiber.ext_from_X f (c.next i) i hi <;>
      simp [zsmul_witness_hom, zsmul_f_apply,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, smul_add]
  · apply homotopyCofiber.ext_from_X' f i hi
    simp [zsmul_f_apply, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc]

/-- The four matrix entries of the cofiber map in the degreewise biproduct coordinates. -/
theorem cofiberMap_component_matrix (s : HomotopySquare f g)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber.XIsoBiprod f i j hij).inv ≫ (cofiberMap s hc).f i ≫
        (homotopyCofiber.XIsoBiprod g i j hij).hom =
      biprod.desc
        (biprod.lift (s.left.f j) (s.witness.hom j i))
        (biprod.lift 0 (s.right.f i)) := by
  obtain rfl := c.next_eq' hij
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp [homotopyCofiber.inlX, homotopyCofiber.fstX, Category.assoc]
    · simp [homotopyCofiber.inlX, homotopyCofiber.sndX, Category.assoc]
  · apply biprod.hom_ext
    · simp [homotopyCofiber.inrX, homotopyCofiber.fstX, Category.assoc]
    · simp [homotopyCofiber.inrX, homotopyCofiber.sndX, Category.assoc]

end HomologicalComplex.HomotopySquare
