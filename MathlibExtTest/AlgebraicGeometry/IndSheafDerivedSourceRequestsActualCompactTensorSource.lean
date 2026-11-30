/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Sites.LeftExact
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource

/-! # Compact tensor support on the two-point indiscrete space -/

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource

local instance : TopologicalSpace Bool := ⊤

-- Independently, the support of the tensor on this space is a subset of two points.
example (F G : TopCat.Sheaf (ModuleCat ℚ) (TopCat.of Bool)) :
    IsCompact (ordinarySupport ℚ (TopCat.of Bool) ((ordinaryTensor ℚ (TopCat.of Bool)).obj (F, G))) :=
  (Set.toFinite _).isCompact

-- The public source applies to compact generators without a Hausdorff assumption.
example (F G : (IsCompactSupported ℚ (TopCat.of Bool)).FullSubcategory) :
    IsCompactSupported ℚ (TopCat.of Bool) ((ordinaryTensor ℚ (TopCat.of Bool)).obj (F.obj, G.obj)) :=
  (actual_compact_tensor_source ℚ (TopCat.of Bool)).compact F G
