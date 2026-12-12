/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuity of the rank of a shifted operator

The rank of $T-zI$ is the ambient dimension except at the finitely many eigenvalues of $T$.
At an eigenvalue the rank drops, but its limit along the punctured neighborhood is still the
ambient dimension.

## Main results

* `Module.End.continuousAt_finrank_range_sub_smul_iff`: the real-valued shifted rank is continuous
  precisely at scalars that are not eigenvalues.
-/

public section

open Filter Topology

namespace Module.End

/-- **Continuity points of the shifted rank.** Let $T$ be an endomorphism of a finite-dimensional
vector space over a nontrivially normed field $K$. The real-valued function sending $z$ in $K$
to the dimension of the range of $T-zI$ is continuous at $a$ if and only if $a$ is not an
eigenvalue of $T$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 15, p. 152](https://linear.axler.net/LADR4e.pdf#page=166), for failure of global
continuity on a nonzero finite-dimensional complex vector space. The pointwise criterion over
nontrivially normed fields, including the zero-space case, is derived here. -/
theorem continuousAt_finrank_range_sub_smul_iff {K V : Type*} [NontriviallyNormedField K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) (a : K) :
    ContinuousAt (fun z : K ↦ (finrank K (LinearMap.range (T - z • (1 : End K V))) : ℝ)) a ↔
      ¬ T.HasEigenvalue a := by
  let f (z : K) : ℝ := finrank K (LinearMap.range (T - z • (1 : End K V)))
  have hfull (z : K) : f z = (finrank K V : ℝ) ↔ ¬ T.HasEigenvalue z := by
    dsimp only [f]
    rw [Nat.cast_inj, hasEigenvalue_iff, eigenspace_def, not_ne_iff, ← Submodule.finrank_eq_zero]
    have h := (T - z • (1 : End K V)).finrank_range_add_finrank_ker
    omega
  have he : ∀ᶠ z in cofinite, ¬ T.HasEigenvalue z := T.finite_hasEigenvalue.compl_mem_cofinite
  have hlim : Tendsto f (𝓝[≠] a) (𝓝 (finrank K V : ℝ)) := by
    apply tendsto_const_nhds.congr'
    exact (he.mono fun z hz ↦ ((hfull z).mpr hz).symm).filter_mono (nhdsNE_le_cofinite a)
  change ContinuousAt f a ↔ _
  rw [continuousAt_iff_punctured_nhds, ← hfull]
  exact ⟨fun h ↦ tendsto_nhds_unique h hlim, fun h ↦ h.symm ▸ hlim⟩

end Module.End
