/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Invertibility detected by the span of positive powers

A polynomial relation with nonzero constant term expresses the identity as a combination of
positive powers. Conversely, all positive powers kill any vector in the kernel.

## Main results

* `Module.End.isUnit_iff_one_mem_span_positive_powers`: in dimension $n$, invertibility is
  equivalent to the identity lying in the span of the first $n$ positive powers.
-/

public section

open Polynomial Submodule

namespace Module.End

/-- **Invertibility from the span of positive powers.** Let $T$ be an endomorphism of an
$n$-dimensional vector space over a field. Then $T$ is invertible exactly when the identity is
a linear combination of the operators $T^k$ with $1\le k\le n$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 22, p. 153](https://linear.axler.net/LADR4e.pdf#page=167), for real or complex
vector spaces. The extension to arbitrary fields is derived here. -/
theorem isUnit_iff_one_mem_span_positive_powers {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : End K V) :
    IsUnit T ↔ (1 : End K V) ∈
      span K (Set.range fun i : Fin (finrank K V) ↦ T ^ ((i : ℕ) + 1)) := by
  let n := finrank K V
  let S := span K (Set.range fun i : Fin n ↦ T ^ ((i : ℕ) + 1))
  change IsUnit T ↔ 1 ∈ S
  constructor
  · intro hT
    let p := minpoly K T
    have h₀ : p.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective ((isUnit_iff T).mp hT).1
    have hd : p.natDegree ≤ n :=
      (natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly T) T.charpoly_monic.ne_zero).trans_eq
        T.charpoly_natDegree
    have hp : aeval T p = 0 := minpoly.aeval K T
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ', pow_zero] at hp
    apply (S.smul_mem_iff h₀).mp
    rw [eq_neg_of_add_eq_zero_right hp]
    refine S.neg_mem (S.sum_mem fun i hi ↦ S.smul_mem _ ?_)
    exact subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  · intro hS
    apply (LinearMap.isUnit_iff_ker_eq_bot T).mpr
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hle : S ≤ (LinearMap.applyₗ (R := K) (M₂ := V) x).ker := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change (T ^ ((i : ℕ) + 1)) x = 0
      rw [pow_succ, mul_apply_eq_comp, hx, map_zero]
    exact hle hS

end Module.End
