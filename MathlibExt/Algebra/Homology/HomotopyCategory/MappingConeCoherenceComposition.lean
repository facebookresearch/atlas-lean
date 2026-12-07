/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeSquareCoherence
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel
public meta import Lean.Elab.Tactic.Omega

/-!
# Composition and interchange of explicit square coherences

Vertical composition adds the side-map homotopies and fillers. Horizontal
composition includes two signed cross terms of degree minus two. Interchange
is expressed by two endpoint primitives and a correction of degree minus three.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex CochainComplex HomComplex

universe v u v' u'

namespace HomologicalComplex.HomotopySquare.Coherence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {K₀ L₀ K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ}
  {f : K₀ ⟶ L₀} {g : K₁ ⟶ L₁} {k : K₂ ⟶ L₂} {l : K₃ ⟶ L₃}

private theorem ofHomotopy_trans {A B : CochainComplex C ℤ} {a b c : A ⟶ B}
    (q : Homotopy a b) (r : Homotopy b c) :
    Cochain.ofHomotopy (q.trans r) = Cochain.ofHomotopy q + Cochain.ofHomotopy r := by
  ext i j hij
  rfl

private theorem ofHomotopy_compRight {A B E : CochainComplex C ℤ} {a b : A ⟶ B}
    (q : Homotopy a b) (c : B ⟶ E) :
    Cochain.ofHomotopy (q.compRight c) =
      (Cochain.ofHomotopy q).comp (Cochain.ofHom c) (add_zero (-1)) := by
  ext i j hij
  simp [Cochain.ofHomotopy, Homotopy.compRight, Cochain.comp_zero_cochain_v]

private theorem ofHomotopy_compLeft {A B E : CochainComplex C ℤ} {a b : B ⟶ E}
    (q : Homotopy a b) (c : A ⟶ B) :
    Cochain.ofHomotopy (q.compLeft c) =
      (Cochain.ofHom c).comp (Cochain.ofHomotopy q) (zero_add (-1)) := by
  ext i j hij
  simp [Cochain.ofHomotopy, Homotopy.compLeft, Cochain.zero_cochain_comp_v]

private theorem square_comp_cochain (s : HomotopySquare f g) (t : HomotopySquare g k) :
    Cochain.ofHomotopy (comp s t).witness =
      (Cochain.ofHomotopy s.witness).comp (Cochain.ofHom t.right) (add_zero (-1)) +
        (Cochain.ofHom s.left).comp (Cochain.ofHomotopy t.witness) (zero_add (-1)) := by
  ext i j hij
  simp [Cochain.ofHomotopy, comp_witness_hom,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v]

/-- Vertical composition adds the endpoint homotopies and degree-minus-two fillers. -/
def vertical {s t r : HomotopySquare f g} (q : Coherence s t) (p : Coherence t r) :
    Coherence s r where
  left := q.left.trans p.left
  right := q.right.trans p.right
  filler := q.filler + p.filler
  boundary := by
    rw [δ_add, q.boundary, p.boundary, ofHomotopy_trans, ofHomotopy_trans]
    simp only [Cochain.comp_add, Cochain.add_comp]
    abel

@[simp]
theorem vertical_filler {s t r : HomotopySquare f g} (q : Coherence s t) (p : Coherence t r) :
    (vertical q p).filler = q.filler + p.filler := rfl

/-- The chosen left endpoint path first changes the first square's side map. -/
def horizontalLeft {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Homotopy (comp s t).left (comp s' t').left :=
  (q.left.compRight t.left).trans (r.left.compLeft s'.left)

/-- The right endpoint uses the same ordering of the two changes. -/
def horizontalRight {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Homotopy (comp s t).right (comp s' t').right :=
  (q.right.compRight t.right).trans (r.right.compLeft s'.right)

/-- The horizontal filler includes the two signed products of side and witness homotopies. -/
def horizontalFiller {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') : Cochain K₀ L₂ (-2) :=
  q.filler.comp (Cochain.ofHom t.right) (add_zero (-2)) +
    (Cochain.ofHom s'.left).comp r.filler (zero_add (-2)) -
    (Cochain.ofHomotopy q.left).comp (Cochain.ofHomotopy t.witness) (by decide) +
    (Cochain.ofHomotopy s'.witness).comp (Cochain.ofHomotopy r.right) (by decide)

/-- The horizontal filler satisfies the boundary equation for the composite squares. -/
theorem horizontal_boundary {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    δ (-2) (-1) (horizontalFiller q r) =
      Cochain.ofHomotopy (comp s t).witness - Cochain.ofHomotopy (comp s' t').witness -
        (Cochain.ofHom f).comp (Cochain.ofHomotopy (horizontalRight q r)) (zero_add (-1)) +
        (Cochain.ofHomotopy (horizontalLeft q r)).comp (Cochain.ofHom k) (add_zero (-1)) := by
  rw [horizontalFiller, δ_add, δ_sub, δ_add, δ_comp_ofHom, δ_ofHom_comp]
  rw [δ_comp _ _ (by decide) 0 0 (-1) (by decide) (by decide) (by decide),
    δ_comp _ _ (by decide) 0 0 (-1) (by decide) (by decide) (by decide)]
  rw [q.boundary, r.boundary, δ_ofHomotopy, δ_ofHomotopy,
    δ_ofHomotopy, δ_ofHomotopy, square_comp_cochain, square_comp_cochain]
  simp only [horizontalLeft, horizontalRight, ofHomotopy_trans,
    ofHomotopy_compLeft, ofHomotopy_compRight, Cochain.comp_add, Cochain.add_comp,
    Cochain.comp_sub, Cochain.sub_comp, Cochain.comp_neg, Cochain.neg_comp,
    Cochain.comp_assoc, Cochain.ofHom_comp, Int.negOnePow_neg,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  abel

/-- Horizontal composition retains the endpoint paths and their degree-minus-two filler. -/
def horizontal {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') : Coherence (comp s t) (comp s' t') where
  left := horizontalLeft q r
  right := horizontalRight q r
  filler := horizontalFiller q r
  boundary := horizontal_boundary q r

@[simp]
theorem horizontal_filler {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    (horizontal q r).filler = horizontalFiller q r := rfl

/-- The endpoint-path cochains are the sums of their two whiskered components. -/
theorem horizontalLeft_cochain {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Cochain.ofHomotopy (horizontalLeft q r) =
      (Cochain.ofHomotopy q.left).comp (Cochain.ofHom t.left) (add_zero (-1)) +
        (Cochain.ofHom s'.left).comp (Cochain.ofHomotopy r.left) (zero_add (-1)) := by
  rw [horizontalLeft, ofHomotopy_trans, ofHomotopy_compRight, ofHomotopy_compLeft]

theorem horizontalRight_cochain {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Cochain.ofHomotopy (horizontalRight q r) =
      (Cochain.ofHomotopy q.right).comp (Cochain.ofHom t.right) (add_zero (-1)) +
        (Cochain.ofHom s'.right).comp (Cochain.ofHomotopy r.right) (zero_add (-1)) := by
  rw [horizontalRight, ofHomotopy_trans, ofHomotopy_compRight, ofHomotopy_compLeft]

/-- The horizontal filler is associative for the specified composite witnesses. -/
theorem horizontal_filler_assoc {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    {r r' : HomotopySquare k l} (q : Coherence s s') (p : Coherence t t')
    (z : Coherence r r') :
    (horizontal (horizontal q p) z).filler = (horizontal q (horizontal p z)).filler := by
  simp only [horizontal_filler, horizontalFiller, horizontal,
    horizontalLeft_cochain, horizontalRight_cochain, square_comp_cochain,
    comp_left, comp_right, Cochain.ofHom_comp, Cochain.comp_add, Cochain.add_comp,
    Cochain.comp_sub, Cochain.sub_comp, Cochain.comp_assoc]
  abel

/-- Additive coefficient transport maps all three specified higher primitives. -/
def mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] {s t : HomotopySquare f g} (q : Coherence s t) :
    Coherence (HomotopySquare.mapCoefficients F s) (HomotopySquare.mapCoefficients F t) where
  left := F.mapHomotopy q.left
  right := F.mapHomotopy q.right
  filler := q.filler.map F
  boundary := by
    rw [δ_map, q.boundary]
    ext i j hij
    simp [Cochain.map_v, Cochain.ofHomotopy, HomotopySquare.mapCoefficients_witness_hom,
      Functor.mapHomotopy, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v]

/-- The cross terms themselves commute with additive coefficient transport. -/
theorem horizontalFiller_mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    (horizontalFiller q r).map F = horizontalFiller (mapCoefficients F q) (mapCoefficients F r) := by
  ext i j hij
  simp [horizontalFiller, mapCoefficients, Cochain.map_v, Cochain.comp_v,
    Cochain.ofHomotopy, Functor.mapHomotopy, HomotopySquare.mapCoefficients_witness_hom,
    F.map_add, F.map_sub, F.map_comp]

/-- Vertical composition is compatible with additive coefficient transport on the filler. -/
theorem vertical_filler_mapCoefficients {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    {s t r : HomotopySquare f g} (q : Coherence s t) (p : Coherence t r) :
    (vertical q p).filler.map F =
      (vertical (mapCoefficients F q) (mapCoefficients F p)).filler := by
  simp only [vertical_filler, Cochain.map_add, mapCoefficients]

/-- The cone-homotopy cochain is given by its shifted-source and target primitives. -/
theorem coneHomotopy_cochain {s t : HomotopySquare f g} (q : Coherence s t) :
    Cochain.ofHomotopy q.coneHomotopy =
      mappingCone.descCochain f q.sourcePrimitive q.targetPrimitive (by decide) := by
  simp [Coherence.coneHomotopy, mappingCone.descHomotopy, Cochain.equivHomotopy]

/-- Vertical composition of coherences realizes vertical composition of cone homotopies. -/
theorem coneHomotopy_vertical {s t r : HomotopySquare f g}
    (q : Coherence s t) (p : Coherence t r) :
    Cochain.ofHomotopy (vertical q p).coneHomotopy =
      Cochain.ofHomotopy (q.coneHomotopy.trans p.coneHomotopy) := by
  rw [ofHomotopy_trans, coneHomotopy_cochain, coneHomotopy_cochain,
    coneHomotopy_cochain]
  simp only [mappingCone.descCochain, Coherence.sourcePrimitive,
    Coherence.targetPrimitive, vertical, ofHomotopy_trans,
    Cochain.comp_add, Cochain.add_comp, neg_add]
  abel

/-- Compose the cone homotopies in the order used by horizontal coherence composition. -/
def horizontalConeHomotopy {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Homotopy (mappingCone.mapOfHomotopy (comp s t).witness)
      (mappingCone.mapOfHomotopy (comp s' t').witness) :=
  (Homotopy.ofEq (mapOfHomotopy_comp s t)).trans
    ((q.coneHomotopy.compRight (mappingCone.mapOfHomotopy t.witness)).trans
      ((r.coneHomotopy.compLeft (mappingCone.mapOfHomotopy s'.witness)).trans
        (Homotopy.ofEq (mapOfHomotopy_comp s' t').symm)))

/-- Horizontal coherence composition realizes the specified composite cone homotopy. -/
theorem coneHomotopy_horizontal {s s' : HomotopySquare f g} {t t' : HomotopySquare g k}
    (q : Coherence s s') (r : Coherence t t') :
    Cochain.ofHomotopy (horizontal q r).coneHomotopy =
      Cochain.ofHomotopy (horizontalConeHomotopy q r) := by
  rw [coneHomotopy_cochain]
  apply (mappingCone.ext_cochain_from_iff f (-2) (-1) (by decide)).2
  constructor
  · simp only [horizontalConeHomotopy, ofHomotopy_trans, Cochain.ofHomotopy_ofEq,
      ofHomotopy_compRight, ofHomotopy_compLeft, coneHomotopy_cochain,
      Cochain.comp_add, Cochain.add_comp, Cochain.comp_assoc,
      mappingCone.inl_descCochain, inl_mapOfHomotopy, inr_mapOfHomotopy,
      horizontal, horizontalFiller, horizontalLeft_cochain,
      Coherence.sourcePrimitive, Coherence.targetPrimitive,
      Cochain.comp_neg, Cochain.neg_comp, Cochain.comp_sub, Cochain.sub_comp]
    abel
  · simp only [horizontalConeHomotopy, ofHomotopy_trans, Cochain.ofHomotopy_ofEq,
      ofHomotopy_compRight, ofHomotopy_compLeft, coneHomotopy_cochain,
      Cochain.comp_add, Cochain.add_comp, Cochain.comp_assoc,
      mappingCone.inr_descCochain, inr_mapOfHomotopy, horizontal,
      horizontalRight_cochain, Coherence.targetPrimitive]
    abel

/-- The degree-minus-two primitive for interchange at the left endpoint. -/
def interchangeLeft {s₁ s₂ : HomotopySquare f g} {t₀ t₁ : HomotopySquare g k}
    (q₂ : Coherence s₁ s₂) (r₁ : Coherence t₀ t₁) : Cochain K₀ K₂ (-2) :=
  (Cochain.ofHomotopy q₂.left).comp (Cochain.ofHomotopy r₁.left) (by decide)

def interchangeRight {s₁ s₂ : HomotopySquare f g} {t₀ t₁ : HomotopySquare g k}
    (q₂ : Coherence s₁ s₂) (r₁ : Coherence t₀ t₁) : Cochain L₀ L₂ (-2) :=
  (Cochain.ofHomotopy q₂.right).comp (Cochain.ofHomotopy r₁.right) (by decide)

/-- The degree-minus-three correction to the horizontal-vertical interchange filler. -/
def interchangeThird {s₁ s₂ : HomotopySquare f g} {t₀ t₁ : HomotopySquare g k}
    (q₂ : Coherence s₁ s₂) (r₁ : Coherence t₀ t₁) : Cochain K₀ L₂ (-3) :=
  q₂.filler.comp (Cochain.ofHomotopy r₁.right) (by decide) -
    (Cochain.ofHomotopy q₂.left).comp r₁.filler (by decide)

/-- The endpoint interchange difference is the boundary of the specified second primitive. -/
theorem interchange_left_boundary {s₀ s₁ s₂ : HomotopySquare f g}
    {t₀ t₁ t₂ : HomotopySquare g k}
    (q₁ : Coherence s₀ s₁) (q₂ : Coherence s₁ s₂)
    (r₁ : Coherence t₀ t₁) (r₂ : Coherence t₁ t₂) :
    δ (-2) (-1) (interchangeLeft q₂ r₁) =
      Cochain.ofHomotopy (horizontal (vertical q₁ q₂) (vertical r₁ r₂)).left -
        Cochain.ofHomotopy (vertical (horizontal q₁ r₁) (horizontal q₂ r₂)).left := by
  rw [interchangeLeft, δ_comp _ _ (by decide) 0 0 (-1)
    (by decide) (by decide) (by decide), δ_ofHomotopy, δ_ofHomotopy]
  simp only [horizontal, horizontalLeft_cochain, vertical, ofHomotopy_trans,
    Cochain.add_comp, Cochain.comp_add, Cochain.sub_comp, Cochain.comp_sub,
    Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  abel

/-- The right-endpoint interchange difference is the boundary of its second primitive. -/
theorem interchange_right_boundary {s₀ s₁ s₂ : HomotopySquare f g}
    {t₀ t₁ t₂ : HomotopySquare g k}
    (q₁ : Coherence s₀ s₁) (q₂ : Coherence s₁ s₂)
    (r₁ : Coherence t₀ t₁) (r₂ : Coherence t₁ t₂) :
    δ (-2) (-1) (interchangeRight q₂ r₁) =
      Cochain.ofHomotopy (horizontal (vertical q₁ q₂) (vertical r₁ r₂)).right -
        Cochain.ofHomotopy (vertical (horizontal q₁ r₁) (horizontal q₂ r₂)).right := by
  rw [interchangeRight, δ_comp _ _ (by decide) 0 0 (-1)
    (by decide) (by decide) (by decide), δ_ofHomotopy, δ_ofHomotopy]
  simp only [horizontal, horizontalRight_cochain, vertical, ofHomotopy_trans,
    Cochain.add_comp, Cochain.comp_add, Cochain.sub_comp, Cochain.comp_sub,
    Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  abel

/-- The two interchange fillers differ by the third boundary and both endpoint corrections. -/
theorem interchange_filler_boundary {s₀ s₁ s₂ : HomotopySquare f g}
    {t₀ t₁ t₂ : HomotopySquare g k}
    (q₁ : Coherence s₀ s₁) (q₂ : Coherence s₁ s₂)
    (r₁ : Coherence t₀ t₁) (r₂ : Coherence t₁ t₂) :
    (horizontal (vertical q₁ q₂) (vertical r₁ r₂)).filler -
        (vertical (horizontal q₁ r₁) (horizontal q₂ r₂)).filler =
      δ (-3) (-2) (interchangeThird q₂ r₁) +
        (interchangeLeft q₂ r₁).comp (Cochain.ofHom k) (add_zero (-2)) -
        (Cochain.ofHom f).comp (interchangeRight q₂ r₁) (zero_add (-2)) := by
  rw [interchangeThird, δ_sub,
    δ_comp _ _ (by decide) (-1) 0 (-2) (by decide) (by decide) (by decide),
    δ_comp _ _ (by decide) 0 (-1) (-2) (by decide) (by decide) (by decide)]
  rw [q₂.boundary, r₁.boundary, δ_ofHomotopy, δ_ofHomotopy]
  simp only [horizontal_filler, vertical_filler, horizontalFiller, interchangeLeft,
    interchangeRight, Cochain.add_comp, Cochain.comp_add, Cochain.sub_comp,
    Cochain.comp_sub, Cochain.comp_assoc, Int.negOnePow_neg, Int.negOnePow_one,
    show (-2 : ℤ).negOnePow = 1 by decide, one_smul, Units.neg_smul]
  abel

end HomologicalComplex.HomotopySquare.Coherence
