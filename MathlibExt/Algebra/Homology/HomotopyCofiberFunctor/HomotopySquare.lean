/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Basic

/-!
# Homotopy-square maps of native cofibers

A square commuting by a specified chain homotopy gives a map between
the native cofibers for any complex shape. Its diagonal blocks are the
source and target maps. The off-diagonal block is the supplied homotopy
on the related indices. The homotopy-square map and the strict-square
map use the same term matrix; an equality witness gives the strict map.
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
  {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ))

private def homotopyMapX (i : ι) :
    (homotopyCofiber φ).X i ⟶ (homotopyCofiber ψ).X i :=
  Terms.mapX φ ψ a b (fun i j _ => H.hom i j) i

@[reassoc (attr := simp)]
private theorem inlX_homotopyMapX (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ homotopyMapX H j =
      a.f i ≫ inlX ψ i j hji + H.hom i j ≫ inrX ψ j :=
  Terms.inlX_mapX φ ψ a b (fun i j _ => H.hom i j) i j hji

@[reassoc (attr := simp)]
private theorem inrX_homotopyMapX (i : ι) :
    inrX φ i ≫ homotopyMapX H i = b.f i ≫ inrX ψ i :=
  Terms.inrX_mapX φ ψ a b (fun i j _ => H.hom i j) i

private theorem square_relation (i j : ι) (hij : c.Rel i j)
    (hj : c.Rel j (c.next j)) :
    a.f j ≫ ψ.f j + H.hom j i ≫ G'.d i j =
      -(F.d j (c.next j) ≫ H.hom (c.next j) j) + φ.f j ≫ b.f j := by
  have hh := H.comm j
  rw [HomologicalComplex.dNext_eq _ hj, HomologicalComplex.prevD_eq _ hij] at hh
  simp only [HomologicalComplex.comp_f] at hh
  rw [hh]
  abel

private theorem square_relation_of_not_rel (i j : ι) (hij : c.Rel i j)
    (hj : ¬ c.Rel j (c.next j)) :
    a.f j ≫ ψ.f j + H.hom j i ≫ G'.d i j = φ.f j ≫ b.f j := by
  have hh := H.comm j
  rw [HomologicalComplex.dNext_eq_zero _ j hj, HomologicalComplex.prevD_eq _ hij] at hh
  simp only [HomologicalComplex.comp_f, zero_add] at hh
  simpa only [add_comm] using hh.symm

private theorem homotopyMapX_comm (i j : ι) (hij : c.Rel i j) :
    homotopyMapX H i ≫ d ψ i j = d φ i j ≫ homotopyMapX H j := by
  apply ext_from_X φ j i hij
  · by_cases hj : c.Rel j (c.next j)
    · have hh := congrArg
        (fun z => -(F.d j (c.next j) ≫ a.f (c.next j) ≫
          inlX ψ (c.next j) j hj) + z ≫ inrX ψ j)
        (square_relation H i j hij hj)
      simpa only [Category.assoc, inlX_homotopyMapX_assoc, inlX_homotopyMapX,
        inrX_homotopyMapX_assoc, inrX_homotopyMapX,
        inlX_d_assoc φ i j (c.next j) hij hj,
        inlX_d_assoc ψ i j (c.next j) hij hj,
        inlX_d φ i j (c.next j) hij hj,
        inlX_d ψ i j (c.next j) hij hj, inrX_d_assoc, inrX_d,
        Preadditive.add_comp, Preadditive.comp_add,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_add, add_assoc,
        a.comm j (c.next j)] using hh
    · have hh := congrArg (fun z => z ≫ inrX ψ j)
        (square_relation_of_not_rel H i j hij hj)
      simpa only [Category.assoc, inlX_homotopyMapX_assoc, inlX_homotopyMapX,
        inrX_homotopyMapX_assoc, inrX_homotopyMapX,
        inlX_d'_assoc φ i j hij hj, inlX_d'_assoc ψ i j hij hj,
        inrX_d_assoc, inrX_d, Preadditive.add_comp, Preadditive.comp_add] using hh
  · simpa only [Category.assoc, inrX_homotopyMapX_assoc, inrX_homotopyMapX,
      inrX_d_assoc, inrX_d] using
      congrArg (fun z => z ≫ inrX ψ j) (b.comm i j)

/-- The native cofiber map of a specified homotopy-commuting square,
for any complex shape and without a predecessor hypothesis. -/
def mapOfHomotopyAnyShape : homotopyCofiber φ ⟶ homotopyCofiber ψ where
  f i := homotopyMapX H i
  comm' i j hij := homotopyMapX_comm H i j hij

/-- The shifted-source inclusion reads both the source-map block and the
specified homotopy block. -/
@[reassoc (attr := simp)]
theorem inlX_mapOfHomotopyAnyShape_f (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (mapOfHomotopyAnyShape H).f j =
      a.f i ≫ inlX ψ i j hji + H.hom i j ≫ inrX ψ j :=
  inlX_homotopyMapX H i j hji

@[reassoc (attr := simp)]
theorem inrX_mapOfHomotopyAnyShape_f (i : ι) :
    inrX φ i ≫ (mapOfHomotopyAnyShape H).f i = b.f i ≫ inrX ψ i :=
  inrX_homotopyMapX H i

/-- The target inclusion remains natural for homotopy squares. -/
@[reassoc (attr := simp)]
theorem inr_mapOfHomotopyAnyShape :
    inr φ ≫ mapOfHomotopyAnyShape H = b ≫ inr ψ := by
  ext i
  exact inrX_mapOfHomotopyAnyShape_f H i

/-- An equality witness gives exactly the strict block map already used
by the arbitrary-shape arrow functor. -/
theorem mapOfHomotopyAnyShape_ofEq (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapOfHomotopyAnyShape (Homotopy.ofEq α.w.symm) = mapArrowHomAnyShape α := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (c.next i) i hi
    · simp
    · simp
  · apply ext_from_X' φ i hi
    simp

section Composition

variable {F'' G'' : HomologicalComplex C c} {θ : F'' ⟶ G''}
  [HasHomotopyCofiber θ] {a' : F' ⟶ F''} {b' : G' ⟶ G''}
  (H' : Homotopy (ψ ≫ b') (a' ≫ θ))

/-- Compose the specified square homotopies using the native homotopy
composition operations and the actual associativity equations. -/
def compSquareHomotopy : Homotopy (φ ≫ (b ≫ b')) ((a ≫ a') ≫ θ) :=
  (Homotopy.ofEq (Category.assoc φ b b').symm).trans
    ((H.compRight b').trans
      ((Homotopy.ofEq (Category.assoc a ψ b')).trans
        ((H'.compLeft a).trans (Homotopy.ofEq (Category.assoc a a' θ).symm))))

@[simp]
theorem compSquareHomotopy_hom (i j : ι) :
    (compSquareHomotopy H H').hom i j =
      H.hom i j ≫ b'.f j + a.f i ≫ H'.hom i j := by
  simp [compSquareHomotopy, Homotopy.trans, Homotopy.ofEq]

/-- The actual native cofiber maps compose with the specified composite
square homotopy, for every complex shape. -/
@[reassoc]
theorem mapOfHomotopyAnyShape_comp :
    mapOfHomotopyAnyShape (compSquareHomotopy H H') =
      mapOfHomotopyAnyShape H ≫ mapOfHomotopyAnyShape H' := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · simp only [HomologicalComplex.comp_f, Category.assoc,
        inlX_mapOfHomotopyAnyShape_f_assoc, inlX_mapOfHomotopyAnyShape_f,
        inrX_mapOfHomotopyAnyShape_f_assoc, inrX_mapOfHomotopyAnyShape_f,
        compSquareHomotopy_hom, Preadditive.comp_add, Preadditive.add_comp]
      abel
    · simp [HomologicalComplex.comp_f, Category.assoc]
  · apply ext_from_X' φ j hj
    simp [HomologicalComplex.comp_f, Category.assoc]

end Composition

end HomologicalComplex.homotopyCofiber
