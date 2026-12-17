/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank–nullity theorem

For a linear map `T : V →ₗ[K] W` from a finite-dimensional vector space over a division ring `K`,
the range of `T` is finite-dimensional and `finrank K V = finrank K (ker T) + finrank K (range T)`,
in the form of S. Axler, *Linear Algebra Done Right*, 4th ed., 3.21.

## Main declarations

* `LinearMap.finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range`
-/

@[expose] public section

open Module

namespace LinearMap

/-- **Rank–nullity theorem.** Let $V$ and $W$ be vector spaces over a division ring $K$, with
$V$ finite-dimensional, and let $T \colon V \to W$ be a linear map. Then the range
$\operatorname{range} T = \{Tv : v \in V\}$ is finite-dimensional, and
$\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$, where
$\operatorname{null} T = \{v \in V : Tv = 0\}$ is the null space of $T$, a subspace of $V$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 3.21, p. 62
(https://linear.axler.net/LADR4e.pdf), proves this for vector spaces over $\mathbb R$ or
$\mathbb C$ (chapter assumptions, p. 51). The extension to any division ring $K$ is derived
here. -/
theorem finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range
    {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (T : V →ₗ[K] W) :
    FiniteDimensional K (range T) ∧
      finrank K V = finrank K (ker T) + finrank K (range T) :=
  ⟨inferInstance, by rw [add_comm, finrank_range_add_finrank_ker]⟩

end LinearMap
