/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingNaturality
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Local quasi-isomorphism comparison under actual boundary vanishing

The two local homology isomorphisms identify the native homology arrow
of a restricted complex map with its ambient homology arrow. This is a
statement at one image degree; it assumes no exactness or vanishing at
outside degrees and gives no global quasi-isomorphism conclusion.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  {K L : HomologicalComplex C d} (f : K ⟶ L) (e : c.Embedding d) [e.IsRelIff] (j : I)
  [K.HasHomology (e.f j)] [L.HasHomology (e.f j)]
  [(K.restriction e).HasHomology j] [(L.restriction e).HasHomology j]

/-- Actual two-sided crossing vanishing at this image degree preserves
and reflects the native local quasi-isomorphism condition. -/
theorem quasiIsoAt_restrictionMap_iff_of_boundaryVanishing
    (houtK : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hinK : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (houtL : e.BoundaryLE j → L.d (e.f j) (d.next (e.f j)) = 0)
    (hinL : e.BoundaryGE j → L.d (d.prev (e.f j)) (e.f j) = 0) :
    QuasiIsoAt (restrictionMap f e) j ↔ QuasiIsoAt f (e.f j) := by
  simp only [quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk (restrictionHomologyIsoOfBoundaryVanishing K e j houtK hinK)
      (restrictionHomologyIsoOfBoundaryVanishing L e j houtL hinL)
      (restrictionHomologyMapOfBoundaryVanishing_naturality e f j houtK houtL).symm)

end HomologicalComplex
