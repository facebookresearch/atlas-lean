/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeHomotopySquare
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel

/-!
# Higher coherence for mapping-cone square maps

Homotopies of the side maps and a degree-minus-two cochain satisfying the
required boundary equation compare two homotopy squares. This coherence
defines a homotopy between the induced cone maps, hence equal maps on homology.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex CochainComplex HomComplex

universe v u

namespace HomologicalComplex.HomotopySquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {g : K' ⟶ L'}

/-- Side-map homotopies and a degree-minus-two filler comparing two homotopy squares. -/
structure Coherence (s t : HomotopySquare f g) where
  left : Homotopy s.left t.left
  right : Homotopy s.right t.right
  filler : Cochain K L' (-2)
  boundary : δ (-2) (-1) filler =
    Cochain.ofHomotopy s.witness - Cochain.ofHomotopy t.witness -
      (Cochain.ofHom f).comp (Cochain.ofHomotopy right) (zero_add (-1)) +
      (Cochain.ofHomotopy left).comp (Cochain.ofHom g) (add_zero (-1))

namespace Coherence

variable {s t : HomotopySquare f g} (q : Coherence s t)

/-- The shifted-source primitive includes the negative left-side homotopy. -/
def sourcePrimitive : Cochain K (mappingCone g) (-2) :=
  -((Cochain.ofHomotopy q.left).comp (mappingCone.inl g) (by decide)) +
    q.filler.comp (Cochain.ofHom (mappingCone.inr g)) (add_zero (-2))

/-- The target primitive is the right-side homotopy followed by the inclusion. -/
def targetPrimitive : Cochain L (mappingCone g) (-1) :=
  (Cochain.ofHomotopy q.right).comp
    (Cochain.ofHom (mappingCone.inr g)) (add_zero (-1))

/-- The defining boundary equation supplies the source row of the cone homotopy. -/
theorem source_equation :
    (mappingCone.inl f).comp
        (Cochain.ofHom (mappingCone.mapOfHomotopy s.witness)) (add_zero (-1)) =
      δ (-2) (-1) (sourcePrimitive q) +
        (Cochain.ofHom f).comp (targetPrimitive q) (zero_add (-1)) +
        (mappingCone.inl f).comp
          (Cochain.ofHom (mappingCone.mapOfHomotopy t.witness)) (add_zero (-1)) := by
  rw [inl_mapOfHomotopy, inl_mapOfHomotopy]
  simp only [sourcePrimitive, targetPrimitive, δ_add, δ_neg,
    δ_comp _ _ (by decide) 0 0 (-1) (by decide) (by decide) (by decide),
    mappingCone.δ_inl, δ_comp_ofHom, δ_ofHomotopy,
    Cochain.comp_add, Cochain.comp_sub, Cochain.add_comp, Cochain.sub_comp,
    Cochain.neg_comp, Cochain.comp_neg, q.boundary]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    Cochain.comp_assoc, Cochain.ofHom_comp]
  abel

/-- The target row is the boundary equation for the right-side homotopy. -/
theorem target_equation :
    Cochain.ofHom (mappingCone.inr f ≫ mappingCone.mapOfHomotopy s.witness) =
      δ (-1) 0 (targetPrimitive q) +
        Cochain.ofHom (mappingCone.inr f ≫ mappingCone.mapOfHomotopy t.witness) := by
  rw [inr_mapOfHomotopy, inr_mapOfHomotopy]
  simp only [targetPrimitive, δ_comp_ofHom, δ_ofHomotopy,
    Cochain.sub_comp, Cochain.ofHom_comp]
  abel

/-- The homotopy between the cone maps induced by the supplied coherence. -/
def coneHomotopy :
    Homotopy (mappingCone.mapOfHomotopy s.witness)
      (mappingCone.mapOfHomotopy t.witness) :=
  mappingCone.descHomotopy f _ _ (sourcePrimitive q) (targetPrimitive q)
    (source_equation q) (target_equation q)

/-- Coherent squares induce the same map on cone homology. -/
theorem homologyMap_eq (i : ℤ) [ (mappingCone f).HasHomology i ]
    [ (mappingCone g).HasHomology i ] :
    homologyMap (mappingCone.mapOfHomotopy s.witness) i =
      homologyMap (mappingCone.mapOfHomotopy t.witness) i :=
  (coneHomotopy q).homologyMap_eq i

/-- Reverse all three supplied primitives to reverse the coherent comparison. -/
def symm : Coherence t s where
  left := q.left.symm
  right := q.right.symm
  filler := -q.filler
  boundary := by
    rw [δ_neg, q.boundary]
    have hl : Cochain.ofHomotopy q.left.symm = -Cochain.ofHomotopy q.left := by
      ext i j hij
      rfl
    have hr : Cochain.ofHomotopy q.right.symm = -Cochain.ofHomotopy q.right := by
      ext i j hij
      rfl
    rw [hl, hr]
    simp only [Cochain.neg_comp, Cochain.comp_neg]
    abel

/-- Shift a coherence, with no additional scalar sign on its degree-minus-two filler. -/
def shift (n : ℤ) : Coherence (shiftSquare s n) (shiftSquare t n) where
  left := q.left.shift n
  right := q.right.shift n
  filler := q.filler.shift n
  boundary := by
    rw [Cochain.δ_shift]
    ext i j hij
    have h := congrArg (fun z => n.negOnePow • z.v (i + n) (j + n) (by omega)) q.boundary
    simpa only [Cochain.units_smul_v, Cochain.shift_v', Cochain.sub_v, Cochain.add_v,
      Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      Cochain.ofHomotopy, Cochain.mk_v, shiftSquare_witness_hom, shiftSquare,
      Homotopy.shift, shiftFunctor_map_f', Linear.comp_units_smul,
      Linear.units_smul_comp, smul_sub, smul_add] using h

/-- The shifted coherence produces the shifted-endpoint cone homotopy. -/
def shiftedConeHomotopy (n : ℤ) :
    Homotopy (mappingCone.mapOfHomotopy (shiftSquare s n).witness)
      (mappingCone.mapOfHomotopy (shiftSquare t n).witness) :=
  (shift q n).coneHomotopy

end Coherence

/-- A degree-minus-two boundary between witnesses defines a coherence with fixed side maps. -/
def coherenceOfWitnessBoundary (a : K ⟶ K') (b : L ⟶ L')
    (H H' : Homotopy (f ≫ b) (a ≫ g)) (γ : Cochain K L' (-2))
    (hγ : δ (-2) (-1) γ = Cochain.ofHomotopy H - Cochain.ofHomotopy H') :
    Coherence (⟨a, b, H⟩ : HomotopySquare f g) ⟨a, b, H'⟩ where
  left := Homotopy.refl a
  right := Homotopy.refl b
  filler := γ
  boundary := by simpa using hγ

/-- A degree-minus-two boundary between witnesses gives a homotopy between their cone maps. -/
def mapOfHomotopy_homotopyOfWitnessBoundary (a : K ⟶ K') (b : L ⟶ L')
    (H H' : Homotopy (f ≫ b) (a ≫ g)) (γ : Cochain K L' (-2))
    (hγ : δ (-2) (-1) γ = Cochain.ofHomotopy H - Cochain.ofHomotopy H') :
    Homotopy (mappingCone.mapOfHomotopy H) (mappingCone.mapOfHomotopy H') :=
  (coherenceOfWitnessBoundary a b H H' γ hγ).coneHomotopy

end HomologicalComplex.HomotopySquare
