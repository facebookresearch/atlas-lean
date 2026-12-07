/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberSquare
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public meta import Mathlib.Tactic.Ext
public meta import Lean.Elab.Tactic.Omega

/-!
# Mapping-cone formulas for squares with a chosen homotopy

The cone map of a homotopy-commutative square has the chosen homotopy as its
off-diagonal matrix entry. Composition uses the two whiskered homotopies.
Additive coefficient transport and shifts preserve this formula, with the shift sign.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex HomComplex

universe v u v' u'

namespace HomologicalComplex.HomotopySquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' K'' L'' : CochainComplex C ℤ}
  {f : K ⟶ L} {g : K' ⟶ L'} {k : K'' ⟶ L''}

/-- The shifted-source column of the cone map contains the chosen homotopy. -/
@[simp]
theorem inl_mapOfHomotopy (s : HomotopySquare f g) :
    (mappingCone.inl f).comp (Cochain.ofHom (mappingCone.mapOfHomotopy s.witness))
        (add_zero (-1)) =
      (Cochain.ofHom s.left).comp (mappingCone.inl g) (zero_add (-1)) +
        (Cochain.ofHomotopy s.witness).comp
          (Cochain.ofHom (mappingCone.inr g)) (add_zero (-1)) := by
  simp [mappingCone.mapOfHomotopy, Cochain.equivHomotopy]

/-- The target column of the cone map is given by the right side map. -/
@[reassoc (attr := simp)]
theorem inr_mapOfHomotopy (s : HomotopySquare f g) :
    mappingCone.inr f ≫ mappingCone.mapOfHomotopy s.witness =
      s.right ≫ mappingCone.inr g :=
  mappingCone.triangleMapOfHomotopy_comm₂ s.witness

@[reassoc (attr := simp)]
theorem inl_v_mapOfHomotopy (s : HomotopySquare f g) (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl f).v i j hij ≫ (mappingCone.mapOfHomotopy s.witness).f j =
      s.left.f i ≫ (mappingCone.inl g).v i j hij +
        s.witness.hom i j ≫ (mappingCone.inr g).f j := by
  have h := Cochain.congr_v (inl_mapOfHomotopy s) i j hij
  simpa only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.add_v, Cochain.ofHomotopy, Cochain.mk_v] using h

@[reassoc (attr := simp)]
theorem inr_f_mapOfHomotopy (s : HomotopySquare f g) (i : ℤ) :
    (mappingCone.inr f).f i ≫ (mappingCone.mapOfHomotopy s.witness).f i =
      s.right.f i ≫ (mappingCone.inr g).f i := by
  simpa only [HomologicalComplex.comp_f] using
    congrArg (fun a => a.f i) (inr_mapOfHomotopy s)

/-- The matrix formula for the cone map in the degreewise biproduct coordinates. -/
theorem mapOfHomotopy_f (s : HomotopySquare f g) (i j : ℤ) (hij : i + 1 = j) :
    (mappingCone.mapOfHomotopy s.witness).f i =
      (mappingCone.fst f).1.v i j hij ≫
        (s.left.f j ≫ (mappingCone.inl g).v j i (by omega) +
          s.witness.hom j i ≫ (mappingCone.inr g).f i) +
        (mappingCone.snd f).v i i (add_zero i) ≫
          s.right.f i ≫ (mappingCone.inr g).f i := by
  apply mappingCone.ext_from f j i hij
  · simp [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
  · simp [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- The cofiber map specializes to `mappingCone.mapOfHomotopy` for cochain complexes. -/
theorem mapOfHomotopy_eq_cofiberMap (s : HomotopySquare f g) :
    mappingCone.mapOfHomotopy s.witness =
      cofiberMap s (fun j : ℤ => ⟨j - 1, by simp⟩) := by
  ext i
  apply homotopyCofiber.ext_from_X f (i + 1) i (by simp)
  · simpa only [mappingCone.inl, Cochain.mk_v, mappingCone.inr] using
      (inl_v_mapOfHomotopy s (i + 1) i (by omega)).trans
        (inlX_cofiberMap s (fun j : ℤ => ⟨j - 1, by simp⟩) (i + 1) i (by simp)).symm
  · simpa only [mappingCone.inr] using
      (inr_f_mapOfHomotopy s i).trans
        (inrX_cofiberMap s (fun j : ℤ => ⟨j - 1, by simp⟩) i).symm

/-- The cone map of the specified composite witness is the composite of the cone maps. -/
theorem mapOfHomotopy_comp (s : HomotopySquare f g) (t : HomotopySquare g k) :
    mappingCone.mapOfHomotopy (comp s t).witness =
      mappingCone.mapOfHomotopy s.witness ≫ mappingCone.mapOfHomotopy t.witness := by
  rw [mapOfHomotopy_eq_cofiberMap, mapOfHomotopy_eq_cofiberMap,
    mapOfHomotopy_eq_cofiberMap, cofiberMap_comp]

@[simp]
theorem mapOfHomotopy_id (f : K ⟶ L) :
    mappingCone.mapOfHomotopy (id f).witness = 𝟙 (mappingCone f) := by
  rw [mapOfHomotopy_eq_cofiberMap, cofiberMap_id]

/-- The cone comparison intertwines coefficient transport and the mapped witness. -/
theorem mapOfHomotopy_mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] (s : HomotopySquare f g) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mappingCone.mapOfHomotopy s.witness) ≫
        (homotopyCofiber.mapHomologicalComplexObjIso g F).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso f F).hom ≫
        mappingCone.mapOfHomotopy (mapCoefficients F s).witness := by
  simp only [mapOfHomotopy_eq_cofiberMap]
  exact cofiberMap_mapCoefficients F s (fun j : ℤ => ⟨j - 1, by simp⟩)

/-- Shift the side maps and the chosen commutativity homotopy of a square. -/
def shiftSquare (s : HomotopySquare f g) (n : ℤ) :
    HomotopySquare (f⟦n⟧') (g⟦n⟧') where
  left := s.left⟦n⟧'
  right := s.right⟦n⟧'
  witness :=
    (Homotopy.ofEq ((shiftFunctor (CochainComplex C ℤ) n).map_comp f s.right).symm).trans
      ((s.witness.shift n).trans
        (Homotopy.ofEq ((shiftFunctor (CochainComplex C ℤ) n).map_comp s.left g)))

/-- Shifting the witness multiplies its reindexed components by `(-1)^n`. -/
@[simp]
theorem shiftSquare_witness_hom (s : HomotopySquare f g) (n i j : ℤ) :
    (shiftSquare s n).witness.hom i j =
      n.negOnePow • s.witness.hom (i + n) (j + n) := by
  simp [shiftSquare, Homotopy.ofEq, Homotopy.trans, Homotopy.shift]

/-- The cone shift comparison transports the specified homotopy square map. -/
theorem mapOfHomotopy_shift (s : HomotopySquare f g) (n : ℤ) :
    (mappingCone.mapOfHomotopy s.witness)⟦n⟧' ≫ (mappingCone.shiftIso g n).hom =
      (mappingCone.shiftIso f n).hom ≫
        mappingCone.mapOfHomotopy (shiftSquare s n).witness := by
  apply (cancel_epi (mappingCone.shiftIso f n).inv).1
  ext i
  apply mappingCone.ext_from (f⟦n⟧') (i + 1) i rfl
  · simp [mappingCone.shiftIso, mappingCone.inl_v_desc_f,
      mappingCone.lift_f_fst_v, mappingCone.lift_f_snd_v,
      inl_v_mapOfHomotopy, shiftSquare_witness_hom,
      Cochain.shift_v', shiftFunctor_map_f', Category.assoc,
      Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self]
  · simp [mappingCone.shiftIso, mappingCone.inr_f_desc_f,
      mappingCone.lift_f_fst_v, mappingCone.lift_f_snd_v,
      inr_f_mapOfHomotopy, Cochain.shift_v', shiftFunctor_map_f', Category.assoc,
      Linear.units_smul_comp, Linear.comp_units_smul]

/-- The cone shift comparison preserves composition with the specified witnesses. -/
theorem mapOfHomotopy_shift_comp (s : HomotopySquare f g) (t : HomotopySquare g k)
    (n : ℤ) :
    (mappingCone.mapOfHomotopy (comp s t).witness)⟦n⟧' ≫
        (mappingCone.shiftIso k n).hom =
      (mappingCone.shiftIso f n).hom ≫
        mappingCone.mapOfHomotopy (shiftSquare s n).witness ≫
        mappingCone.mapOfHomotopy (shiftSquare t n).witness := by
  rw [mapOfHomotopy_comp, Functor.map_comp, Category.assoc,
    mapOfHomotopy_shift, ← Category.assoc, mapOfHomotopy_shift, Category.assoc]

end HomologicalComplex.HomotopySquare
