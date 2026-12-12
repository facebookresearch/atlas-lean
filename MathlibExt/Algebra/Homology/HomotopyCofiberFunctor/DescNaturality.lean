/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Functor

/-!
# Descendant naturality for arbitrary complex shapes

The native cofiber descendant is natural for every strict arrow square
when its target maps and specified null-homotopy components are compatible.
The compatibility is required only at related indices. This uses the
arbitrary-shape strict block map and no global predecessor condition.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' K K' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The descendant naturality square is determined by the actual target
maps and their homotopies on the related indices. -/
@[reassoc]
theorem mapArrowHomAnyShape_desc_naturality
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) (α : G ⟶ K) (α' : G' ⟶ K')
    (H : Homotopy (φ ≫ α) 0) (H' : Homotopy (ψ ≫ α') 0) (k : K ⟶ K')
    (hα : a.right ≫ α' = α ≫ k)
    (hH : ∀ i j, c.Rel j i → a.left.f i ≫ H'.hom i j = H.hom i j ≫ k.f j) :
    mapArrowHomAnyShape a ≫ desc ψ α' H' = desc φ α H ≫ k := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · simp only [HomologicalComplex.comp_f]
      rw [inlX_mapArrowHomAnyShape_assoc, inlX_desc_f, inlX_desc_f_assoc]
      exact hH (c.next j) j hj
    · simp only [HomologicalComplex.comp_f]
      rw [inrX_mapArrowHomAnyShape_assoc, inrX_desc_f, inrX_desc_f_assoc]
      exact HomologicalComplex.congr_hom hα j
  · apply ext_from_X' φ j hj
    simp only [HomologicalComplex.comp_f]
    rw [inrX_mapArrowHomAnyShape_assoc, inrX_desc_f, inrX_desc_f_assoc]
    exact HomologicalComplex.congr_hom hα j

end HomologicalComplex.homotopyCofiber
