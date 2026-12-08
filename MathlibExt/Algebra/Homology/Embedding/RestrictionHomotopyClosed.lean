/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Restriction
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Homotopy restriction on a closed image of complex shapes

Restriction along a relation-reflecting embedding preserves chain
homotopies when its image is closed under both incoming and outgoing
edges. The restricted homotopy has exactly the original components on
the image. Incoming closure is required for homotopies themselves, even
though the cofiber object restriction comparison only needs outgoing
closure. No predecessor condition is imposed on either shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncGE] [e.IsTruncLE]
  {K L : HomologicalComplex C c'} {f g : K ⟶ L}

private theorem not_rel_prev_image (i : ι) (hi : ¬ c.Rel (c.prev i) i) :
    ¬ c'.Rel (c'.prev (e.f i)) (e.f i) := by
  intro h
  obtain ⟨j, hj⟩ := e.mem_prev h
  rw [← hj] at h
  have hs : c.Rel j i := (e.rel_iff j i).1 h
  have heq : c.prev i = j := c.prev_eq' hs
  exact hi (heq.symm ▸ hs)

/-- Restrict an actual chain homotopy to an image closed under both
incoming and outgoing edges. -/
def restrictClosed (h : _root_.Homotopy f g) :
    _root_.Homotopy (HomologicalComplex.restrictionMap f e)
      (HomologicalComplex.restrictionMap g e) where
  hom i j := h.hom (e.f i) (e.f j)
  zero i j hji := h.zero (e.f i) (e.f j) (fun hs => hji ((e.rel_iff j i).1 hs))
  comm i := by
    have hh := h.comm (e.f i)
    by_cases hn : c.Rel i (c.next i)
    · by_cases hp : c.Rel (c.prev i) i
      · rw [HomologicalComplex.dNext_eq _ hn, HomologicalComplex.prevD_eq _ hp]
        rw [HomologicalComplex.dNext_eq _ (e.rel hn),
          HomologicalComplex.prevD_eq _ (e.rel hp)] at hh
        exact hh
      · rw [HomologicalComplex.dNext_eq _ hn, HomologicalComplex.prevD_eq_zero _ i hp]
        rw [HomologicalComplex.dNext_eq _ (e.rel hn),
          HomologicalComplex.prevD_eq_zero _ (e.f i) (not_rel_prev_image e i hp)] at hh
        exact hh
    · have hn' : ¬ c'.Rel (e.f i) (c'.next (e.f i)) :=
        HomologicalComplex.homotopyCofiber.not_rel_next_of_not_rel_next e i hn
      by_cases hp : c.Rel (c.prev i) i
      · rw [HomologicalComplex.dNext_eq_zero _ i hn, HomologicalComplex.prevD_eq _ hp]
        rw [HomologicalComplex.dNext_eq_zero _ (e.f i) hn',
          HomologicalComplex.prevD_eq _ (e.rel hp)] at hh
        exact hh
      · rw [HomologicalComplex.dNext_eq_zero _ i hn, HomologicalComplex.prevD_eq_zero _ i hp]
        rw [HomologicalComplex.dNext_eq_zero _ (e.f i) hn',
          HomologicalComplex.prevD_eq_zero _ (e.f i) (not_rel_prev_image e i hp)] at hh
        exact hh

@[simp]
theorem restrictClosed_hom (h : _root_.Homotopy f g) (i j : ι) :
    (restrictClosed e h).hom i j = h.hom (e.f i) (e.f j) := rfl

theorem restrictClosed_trans {f₁ f₂ f₃ : K ⟶ L}
    (h₁ : _root_.Homotopy f₁ f₂) (h₂ : _root_.Homotopy f₂ f₃) :
    restrictClosed e (h₁.trans h₂) = (restrictClosed e h₁).trans (restrictClosed e h₂) := by
  ext i j
  rfl

theorem restrictClosed_symm (h : _root_.Homotopy f g) :
    restrictClosed e h.symm = (restrictClosed e h).symm := by
  ext i j
  rfl

end Homotopy

namespace ComplexShape.Embedding

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncGE] [e.IsTruncLE]

/-- The closed-image restriction functor on native homotopy categories. -/
def restrictionHomotopyFunctorClosed : HomotopyCategory C c' ⥤ HomotopyCategory C c :=
  CategoryTheory.Quotient.lift _ (e.restrictionFunctor C ⋙ HomotopyCategory.quotient C c) (by
    rintro K L f g ⟨h⟩
    exact HomotopyCategory.eq_of_homotopy _ _ (Homotopy.restrictClosed e h))

/-- Closed-image homotopy restriction is induced by the canonical complex restriction functor. -/
def restrictionHomotopyFunctorClosedFactors :
    HomotopyCategory.quotient C c' ⋙ restrictionHomotopyFunctorClosed (C := C) e ≅
      e.restrictionFunctor C ⋙ HomotopyCategory.quotient C c :=
  Iso.refl _

end ComplexShape.Embedding
