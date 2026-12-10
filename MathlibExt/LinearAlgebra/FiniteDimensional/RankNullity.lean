/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank–nullity theorem over `ℝ` or `ℂ`

For a linear map `T : V →ₗ[𝕜] W` from a finite-dimensional vector space over `𝕜 = ℝ` or `ℂ`, the
range of `T` is finite-dimensional and `finrank 𝕜 V = finrank 𝕜 (ker T) + finrank 𝕜 (range T)`,
in the form of S. Axler, *Linear Algebra Done Right*, 4th ed., 3.21.

## Main declarations

* `LinearMap.finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range`
-/

@[expose] public section

open Module

namespace LinearMap

/-- **Rank–nullity theorem.** Let $V$ and $W$ be vector spaces over $\mathbb F$, where
$\mathbb F$ is $\mathbb R$ or $\mathbb C$, with $V$ finite-dimensional, and let
$T \colon V \to W$ be a linear map. Then the range
$\operatorname{range} T = \{Tv : v \in V\}$ is finite-dimensional, and
$\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$, where
$\operatorname{null} T = \{v \in V : Tv = 0\}$ is the null space of $T$, a subspace of $V$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 3.21 (the fundamental
theorem of linear maps). -/
theorem finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range
    {𝕜 V W : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 V] (T : V →ₗ[𝕜] W) :
    FiniteDimensional 𝕜 (range T) ∧
      finrank 𝕜 V = finrank 𝕜 (ker T) + finrank 𝕜 (range T) :=
  ⟨inferInstance, by rw [add_comm, finrank_range_add_finrank_ker]⟩

end LinearMap
