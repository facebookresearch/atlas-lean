/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Detecting a direct sum by its dimension

The dimension of a sum of finite-dimensional subspaces equals the sum of their dimensions
exactly when each vector of the sum has a unique decomposition.
-/

@[expose] public section

namespace Submodule

open Module

/-- **Dimension criterion for uniqueness of a subspace decomposition.** Let $(U_i)_{i\in I}$ be a
finite family of finite-dimensional subspaces of a left vector space over a division ring $K$.
Every vector of $\sum_{i\in I} U_i$ has a unique expression as a sum of vectors $u_i\in U_i$ if
and only if $\dim_K (\sum_{i\in I} U_i) = \sum_{i\in I} \dim_K U_i$. The sum need not be the
whole ambient space.

Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 3.94, p. 98
(https://linear.axler.net/LADR4e.pdf), for a finite-dimensional real or complex ambient space.
The extension to arbitrary division rings and to ambient spaces of any dimension is derived here. -/
theorem iSupIndep_iff_finrank_iSup_eq_sum {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Fintype ι] (U : ι → Submodule K V) [∀ i, FiniteDimensional K (U i)] :
    iSupIndep U ↔ finrank K ↥(⨆ i, U i) = ∑ i, finrank K (U i) := by
  classical
  let σ := DirectSum.coeLinearMap U
  have hr := σ.finrank_range_add_finrank_ker
  rw [show σ.range = ⨆ i, U i from DirectSum.range_coeLinearMap, finrank_directSum] at hr
  rw [iSupIndep_iff_dfinsupp_lsum_injective]
  change Function.Injective σ ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

end Submodule
