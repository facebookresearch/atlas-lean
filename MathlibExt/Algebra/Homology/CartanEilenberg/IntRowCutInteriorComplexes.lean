/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutComplexMaps

/-!
# Interior comparison isomorphisms for row cuts

Retaining the incoming and middle components makes the boundary comparison an isomorphism.
Retaining the additional neighboring degree makes the homology comparison an isomorphism.

The resulting isomorphisms of resolution complexes are the column maps of the cut inclusion or
projection and commute with their augmentations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v uI

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
  {I : Type uI} {c : ComplexShape I} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

section Inclusion

variable [e.IsTruncGE] {i j : I} {p : ℤ}
  (hi : e.f i = p) (hj : e.f j = (ComplexShape.down ℤ).prev p)

/-- The interior boundary inclusion is an isomorphism of resolution complexes. -/
def rowCutBoundaryInclusionIso :
    hBoundaries (Q.rowCutBicomplex e) p ≅ hBoundaries Q.bicomplex p := by
  let f := hBoundaryColumnMap (Q.rowCutBicomplexInclusion e) p
  letI (n : ℕ) : IsIso (f.f n) := by
    change IsIso (boundariesMap ((Q.bicomplex.flip.X (n : ℤ)).ιStupidTrunc e) p)
    letI := (Q.bicomplex.flip.X (n : ℤ)).isIso_ιStupidTrunc_f e hi
    letI := (Q.bicomplex.flip.X (n : ℤ)).isIso_ιStupidTrunc_f e hj
    exact isIso_boundariesMap_of_isIso_components _ p
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

/-- The interior homology inclusion is an isomorphism of resolution complexes. -/
def rowCutHomologyInclusionIso :
    hHomologyCx (Q.rowCutBicomplex e) p ≅ hHomologyCx Q.bicomplex p := by
  let f := hHomologyColumnMap (Q.rowCutBicomplexInclusion e) p
  letI (n : ℕ) : IsIso (f.f n) := by
    change IsIso (homologyMap ((Q.bicomplex.flip.X (n : ℤ)).ιStupidTrunc e) p)
    exact (Q.bicomplex.flip.X (n : ℤ)).isIso_homologyMap_ιStupidTrunc e hi hj
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

@[simp]
theorem rowCutBoundaryInclusionIso_hom :
    (Q.rowCutBoundaryInclusionIso e hi hj).hom = hBoundaryColumnMap (Q.rowCutBicomplexInclusion e) p := rfl

@[simp]
theorem rowCutHomologyInclusionIso_hom :
    (Q.rowCutHomologyInclusionIso e hi hj).hom = hHomologyColumnMap (Q.rowCutBicomplexInclusion e) p := rfl

end Inclusion

section Projection

variable [e.IsTruncLE] {i : I} {p : ℤ} (hi : e.f i = p)

/-- The boundary projection is an isomorphism when its incoming degree is retained. -/
def rowCutBoundaryProjectionIso {j : I} (hj : e.f j = (ComplexShape.down ℤ).prev p) :
    hBoundaries Q.bicomplex p ≅ hBoundaries (Q.rowCutBicomplex e) p := by
  let f := hBoundaryColumnMap (Q.rowCutBicomplexProjection e) p
  letI (n : ℕ) : IsIso (f.f n) := by
    change IsIso (boundariesMap ((Q.bicomplex.flip.X (n : ℤ)).πStupidTrunc e) p)
    letI := (Q.bicomplex.flip.X (n : ℤ)).isIso_πStupidTrunc_f e hi
    letI := (Q.bicomplex.flip.X (n : ℤ)).isIso_πStupidTrunc_f e hj
    exact isIso_boundariesMap_of_isIso_components _ p
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

/-- The interior homology projection is an isomorphism when its outgoing degree is retained. -/
def rowCutHomologyProjectionIso {j : I} (hj : e.f j = (ComplexShape.down ℤ).next p) :
    hHomologyCx Q.bicomplex p ≅ hHomologyCx (Q.rowCutBicomplex e) p := by
  let f := hHomologyColumnMap (Q.rowCutBicomplexProjection e) p
  letI (n : ℕ) : IsIso (f.f n) := by
    change IsIso (homologyMap ((Q.bicomplex.flip.X (n : ℤ)).πStupidTrunc e) p)
    exact (Q.bicomplex.flip.X (n : ℤ)).isIso_homologyMap_πStupidTrunc e hi hj
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

@[simp]
theorem rowCutBoundaryProjectionIso_hom {j : I} (hj : e.f j = (ComplexShape.down ℤ).prev p) :
    (Q.rowCutBoundaryProjectionIso e hi hj).hom = hBoundaryColumnMap (Q.rowCutBicomplexProjection e) p := rfl

@[simp]
theorem rowCutHomologyProjectionIso_hom {j : I} (hj : e.f j = (ComplexShape.down ℤ).next p) :
    (Q.rowCutHomologyProjectionIso e hi hj).hom = hHomologyColumnMap (Q.rowCutBicomplexProjection e) p := rfl

end Projection
end CategoryTheory.CartanEilenbergResolutionInt
