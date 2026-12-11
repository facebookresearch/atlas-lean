/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.DirectSum.Module

/-!
# Dimensions of nonzero eigenspaces and the rank of an operator

An eigenspace for a nonzero eigenvalue lies in the range. Since these eigenspaces are independent,
their dimensions can be added without exceeding the dimension of the range.

## Main results

* `Module.End.sum_finrank_eigenspace_le_finrank_range`: rank bounds the total geometric
  multiplicity of the nonzero eigenvalues.
-/

public section

open scoped DirectSum

namespace Module.End

open Classical in
/-- **Rank bound for the eigenspaces associated to nonzero eigenvalues.** Let $T$ be a linear
operator on a finite-dimensional vector space over a field $K$. Sum the dimensions of the
eigenspaces of $T$ for its distinct nonzero eigenvalues in $K$, counting each eigenspace once.
This sum is at most the dimension of the range of $T$; an empty sum is zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 8, p. 172](https://linear.axler.net/LADR4e.pdf#page=186), for real or complex
vector spaces. The extension to arbitrary fields is derived here. -/
theorem sum_finrank_eigenspace_le_finrank_range {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) :
    (∑ a : {μ : T.Eigenvalues // (μ : K) ≠ 0}, finrank K (T.eigenspace (a.val : K))) ≤
      finrank K T.range := by
  let ι := {μ : T.Eigenvalues // (μ : K) ≠ 0}
  let E (a : ι) := T.eigenspace (a.val : K)
  have hInd : iSupIndep E := T.eigenspaces_iSupIndep.comp
    (Subtype.val_injective.comp Subtype.val_injective)
  have hle : iSup E ≤ T.range := by
    refine iSup_le fun a x hx ↦ ?_
    apply (T.range.smul_mem_iff a.property).mp
    exact ⟨x, mem_eigenspace_iff.mp hx⟩
  let F := DirectSum.coeLinearMap E
  have hinj : Function.Injective F := hInd.dfinsupp_lsum_injective
  calc
    _ = finrank K (⨁ a, E a) := (finrank_directSum (R := K) fun a ↦ ↥(E a)).symm
    _ = finrank K F.range := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ finrank K T.range := by
      apply Submodule.finrank_mono
      change (DirectSum.coeLinearMap E).range ≤ T.range
      rwa [DirectSum.range_coeLinearMap]

end Module.End
