/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

/-! Tests for `MathlibExt.AlgebraicGeometry.RootsOfUnityScheme`. -/

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

namespace RootsOfUnitySchemeTest

#check @rootsOfUnityScheme
#check @rootsOfUnitySchemeHom
#check @isFinite_and_etale_rootsOfUnitySchemeHom
#check @etale_tensor_rootsOfUnityAlgebra

/-- Over a scheme on which `2` is invertible, `μ₂` is finite étale. -/
example (X : Scheme.{0}) (h : IsUnit (2 : Γ(X, ⊤))) :
    IsFinite (rootsOfUnitySchemeHom X 2) ∧ Etale (rootsOfUnitySchemeHom X 2) :=
  isFinite_and_etale_rootsOfUnitySchemeHom X 2 (by exact_mod_cast h)

/-- `μ₁` is finite étale over every scheme. -/
example (X : Scheme.{0}) : Etale (rootsOfUnitySchemeHom X 1) :=
  etale_rootsOfUnitySchemeHom X 1 (by simp)

/-- Over a ring in which `3` is a unit, adjoining a cube root of unity is étale. -/
example : Algebra.Etale ℚ (TensorProduct ℤ ℚ (rootsOfUnityAlgebra 3)) :=
  etale_tensor_rootsOfUnityAlgebra 3 ℚ (by norm_num)

end RootsOfUnitySchemeTest
