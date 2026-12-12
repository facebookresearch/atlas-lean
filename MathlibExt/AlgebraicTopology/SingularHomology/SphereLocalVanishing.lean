/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.SphereLocal

/-!
# Vanishing of local homology of spheres

If `M` is homeomorphic to the unit sphere `Sᵐ ⊆ ℝᵐ⁺¹`, then for every point `x` of `M` and
every abelian group `G`, the local homology `H_j(M, M \ {x}; G)` vanishes for `j ≠ m`
(`AlgebraicTopology.isZero_localSingularHomology_of_homeomorph_sphere`).
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicTopology

/-- **Local homology of a sphere off its dimension.** If `M` is homeomorphic to the unit sphere
$S^m \subseteq \mathbb{R}^{m+1}$, then $H_j(M, M \setminus \{x\}; G) = 0$ for every abelian group
$G$, every $x \in M$ and every $j \ne m$. -/
theorem isZero_localSingularHomology_of_homeomorph_sphere (G : AddCommGrpCat.{0})
    {M : TopCat.{0}} {m : ℕ} (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (x : M) {j : ℕ} (hj : j ≠ m) : IsZero (localSingularHomology G j M x) := by
  obtain ⟨e⟩ := (hasEuclideanChartAt_of_homeomorph_sphere h x).nonempty_localSingularHomologyIso
    (isClosed_singleton_of_homeomorph_sphere h x) G j
  rw [ite_eq_right (by exact hj)] at e
  exact (isZero_zero _).of_iso e

end AlgebraicTopology
