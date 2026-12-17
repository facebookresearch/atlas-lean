/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Quaternion.LeftIdeal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Quaternion

namespace QuaternionAlgebra

/-- The lattice spanned by `½, ½ i, ½ j, ½ k` in `ℍ[ℚ,-1,-1]`. -/
private abbrev halfLattice : Submodule ℤ ℍ[ℚ,-1,-1] :=
  Submodule.span ℤ {⟨1 / 2, 0, 0, 0⟩, ⟨0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩}

/-- A left ideal need not be contained in the lattice acting on it: `halfLattice` is a full,
left `ℤ · 1`-stable lattice that contains `½ i`, which `ℤ · 1` does not. -/
example : IsLeftIdeal (1 : Submodule ℤ ℍ[ℚ,-1,-1]) halfLattice ∧
    ¬ halfLattice ≤ (1 : Submodule ℤ ℍ[ℚ,-1,-1]) := by
  refine ⟨⟨Submodule.fg_span (Set.toFinite _), ?_, by rw [one_mul]⟩, fun h => ?_⟩
  · rw [Submodule.span_span_of_tower, eq_top_iff]
    intro q _
    have hq : q = (2 * q.re) • (⟨1 / 2, 0, 0, 0⟩ : ℍ[ℚ,-1,-1]) +
        (2 * q.imI) • (⟨0, 1 / 2, 0, 0⟩ : ℍ[ℚ,-1,-1]) +
        (2 * q.imJ) • (⟨0, 0, 1 / 2, 0⟩ : ℍ[ℚ,-1,-1]) +
        (2 * q.imK) • (⟨0, 0, 0, 1 / 2⟩ : ℍ[ℚ,-1,-1]) := by
      ext <;> simp <;> ring
    rw [hq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · obtain ⟨n, hn⟩ := Submodule.mem_one.1
      (h (Submodule.subset_span (by simp) : (⟨0, 1 / 2, 0, 0⟩ : ℍ[ℚ,-1,-1]) ∈ halfLattice))
    have := congrArg QuaternionAlgebra.imI hn
    simp at this

/-- The lattice spanned by `1 + j` and `i + k` in `ℍ[ℚ,-1,-1]`. -/
private abbrev pairLattice : Submodule ℤ ℍ[ℚ,-1,-1] :=
  Submodule.span ℤ {⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩}

/-- The right order multiplies on the right: `k` lies in the right order of `pairLattice`, since
`(1 + j) k = i + k` and `(i + k) k = -(1 + j)`, but `k (1 + j) = k - i` is not in the lattice. -/
example : (⟨0, 0, 0, 1⟩ : ℍ[ℚ,-1,-1]) ∈ rightOrder pairLattice ∧
    (⟨0, 0, 0, 1⟩ : ℍ[ℚ,-1,-1]) * ⟨1, 0, 1, 0⟩ ∉ pairLattice := by
  refine ⟨mem_rightOrder.2 fun y hy => ?_, fun h => ?_⟩
  · obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hy
    refine Submodule.mem_span_pair.2 ⟨-n, m, ?_⟩
    ext <;> simp
  · obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.1 h
    have h0 := congrArg QuaternionAlgebra.re hmn
    have h1 := congrArg QuaternionAlgebra.imI hmn
    have h3 := congrArg QuaternionAlgebra.imK hmn
    simp at h0 h1 h3
    rw [h3] at h1
    norm_num at h1

end QuaternionAlgebra
