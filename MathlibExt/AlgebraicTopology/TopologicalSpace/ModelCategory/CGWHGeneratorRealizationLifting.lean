/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.MorphismProperty.PushoutProduct
public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHRealization
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHModelStructure
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.BoundaryRLPSingularRLPReflection
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.HornRLPSingularRLP
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Realization orthogonals from the original generators

The realization/singular adjunction identifies right orthogonals of realized
simplicial monomorphisms and anodyne extensions with the actual native trivial
fibrations and fibrations. Both equalities use the original boundary/horn
generators and the already constructed CGWH model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.MorphismProperty HomotopicalAlgebra
open scoped CGWH.modelCategory

namespace CGWH.modelCategory

/-- Realized monomorphisms have the native trivial fibrations as right orthogonal. -/
theorem cgwhRealizedMonomorphisms_rlp_eq :
    ((monomorphisms SSet.{v}).strictMap SSet.toCGWH.{u, v}).rlp =
      trivialFibrations CGWH.{u, v} := by
  let S := CGWH.cgwhToTop.{u, v} ⋙ TopCat.toSSet.{v}
  rw [strictMap_rlp_eq_inverseImage_rlp _ SSet.toCGWH.{u, v} S
    SSet.sSetCGWHAdj, SSet.rlp_monomorphisms]
  have hNative := CGWH.cofibrantGenerationData.{u, v}.I_rlp
  change CGWH.realizedBoundaryInclusions.{u, v}.rlp =
    trivialFibrations CGWH.{u, v} at hNative
  rw [← hNative]
  ext X Y f
  rw [CGWH.realizedBoundaryInclusions_rlp,
    CompactlyGenerated.realizedBoundaryInclusions_rlp]
  change SSet.modelCategoryQuillen.I.rlp (TopCat.toSSet.map (CGWH.cgwhToTop.map f)) ↔
    TopCat.realizedBoundaryInclusions.rlp (CGWH.cgwhToTop.map f)
  rw [TopCat.boundaryRLP_eq_inverseImage_I_rlp]
  rfl

/-- Realized anodyne extensions have the native fibrations as right orthogonal. -/
theorem cgwhRealizedAnodyneExtensions_rlp_eq :
    (SSet.anodyneExtensions.{v}.strictMap SSet.toCGWH.{u, v}).rlp =
      fibrations CGWH.{u, v} := by
  let S := CGWH.cgwhToTop.{u, v} ⋙ TopCat.toSSet.{v}
  have hSource : SSet.anodyneExtensions.{v}.rlp = SSet.modelCategoryQuillen.J.rlp := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact SSet.modelCategoryQuillen.J.rlp_llp_rlp
  rw [strictMap_rlp_eq_inverseImage_rlp _ SSet.toCGWH.{u, v} S
    SSet.sSetCGWHAdj, hSource]
  have hNative := CGWH.cofibrantGenerationData.{u, v}.J_rlp
  change CGWH.realizedHornInclusions.{u, v}.rlp = fibrations CGWH.{u, v} at hNative
  rw [← hNative]
  ext X Y f
  rw [CGWH.realizedHornInclusions_rlp,
    CompactlyGenerated.realizedHornInclusions_rlp]
  change SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map (CGWH.cgwhToTop.map f)) ↔
    TopCat.realizedHornInclusions.rlp (CGWH.cgwhToTop.map f)
  exact TopCat.hornRLP_iff_toSSet_mem_J_rlp.symm

end CGWH.modelCategory
