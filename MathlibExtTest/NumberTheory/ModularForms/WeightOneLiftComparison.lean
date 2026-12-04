/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.WeightOneLiftComparison

open MetaMathlibExt.WeightOneLiftComparison

/-- A representation with open kernel has finite image: `ρ g ^ [GQ : ker ρ] = 1`. -/
example {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (h : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ρ g ^ ρ.ker.index = 1 :=
  (pow_index_ker_eq_one ρ h g).1
