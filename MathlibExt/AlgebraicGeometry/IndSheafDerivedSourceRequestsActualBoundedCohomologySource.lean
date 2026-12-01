/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels

/-!
# Bounded cohomology of bounded ind-sheaf complexes

Let `k` be a field and `X` a topological space, with the abelian source data supplied by
`CompactSheafSource k X`. If the terms of a cochain complex of ind-sheaves vanish outside
an interval, its cohomology under the canonical derived-category functor `Q` is bounded:
it vanishes outside some interval.

## References

* Andrea D’Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic
  D-modules*, Publications Mathématiques de l’IHÉS 123 (2016), 69–197, §2.2, p. 76,
  https://doi.org/10.1007/s10240-015-0076-y. This section introduces the bounded derived
  category of ind-sheaves on a good topological space. The implication here uses only the
  given abelian structure, so it needs no separate good-space hypothesis.
-/

namespace MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels

local instance (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X] :
    Preadditive (IndSheaf k X) := Abelian.toPreadditive

attribute [local instance] HasDerivedCategory.standard

/-- The original Q carries every literal bounded Ind complex into bounded cohomology. -/
public theorem actual_bounded_cohomology_source (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X] : BoundedCohomologySource k X := by
  refine ⟨fun K ↦ ?_⟩
  obtain ⟨a, b, hK⟩ := K.property
  refine ⟨a, b, fun n hn ↦ ?_⟩
  exact ((DerivedCategory.homologyFunctorFactors (IndSheaf k X) n).app K.obj).isZero_iff.mpr
    (HomologicalComplex.ExactAt.of_isZero (hK n hn)).isZero_homology

end MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
