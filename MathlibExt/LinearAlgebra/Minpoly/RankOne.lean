/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The minimal polynomial of a rank-one operator

On its range, a rank-one operator acts by multiplication by its trace. In dimension at least two
it cannot be scalar on the whole space, so the resulting quadratic annihilator is minimal.

## Main results

* `Module.End.minpoly_eq_X_mul_X_sub_C_trace_of_finrank_range_one`: the minimal polynomial of a
  rank-one operator in dimension at least two is $X(X-\operatorname{tr} T)$.
-/

public section

open Polynomial

namespace Module.End

/-- **Minimal polynomial of a rank-one operator.** Let $T$ be an endomorphism of a
finite-dimensional vector space of dimension at least two over a field. If the range of $T$ has
dimension one, its minimal polynomial is $X(X-\operatorname{tr} T)$, including $X^2$ when the
trace vanishes.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 3(b), p. 151](https://linear.axler.net/LADR4e.pdf#page=165), for the operator
whose matrix in the standard basis has every entry equal to one over the reals or the complex
numbers, in dimension at least two. The formula for arbitrary rank-one operators over any field is
derived here. -/
theorem minpoly_eq_X_mul_X_sub_C_trace_of_finrank_range_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V)
    (hr : finrank K (LinearMap.range T) = 1) (hd : 2 ≤ finrank K V) :
    minpoly K T = X * (X - C (LinearMap.trace K V T)) := by
  let : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  let R := LinearMap.range T
  let A : End K R := T.rangeRestrict.comp R.subtype
  obtain ⟨c, hA, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr A
  have htr : LinearMap.trace K V T = c := calc
    _ = LinearMap.trace K R A := LinearMap.trace_comp_comm' T.rangeRestrict R.subtype
    _ = c := by rw [hA, map_smul, LinearMap.trace_id, hr]; simp
  have hsq : T ^ 2 = c • T := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hA (T.rangeRestrict x))
  have hdiv : minpoly K T ∣ X * (X - C c) := by
    apply minpoly.dvd
    rw [map_mul, map_sub, aeval_X, aeval_C, mul_sub, ← pow_two, hsq,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, sub_self]
  have hdeg : 2 ≤ (minpoly K T).natDegree := by
    apply (minpoly.two_le_natDegree_iff (LinearMap.isIntegral T)).mpr
    rintro ⟨a, ha⟩
    rw [← ha, Algebra.algebraMap_eq_smul_one] at hr
    by_cases h : a = 0
    · rw [h, zero_smul, LinearMap.range_zero, finrank_bot] at hr
      omega
    · rw [LinearMap.range_smul _ _ h] at hr
      change finrank K (LinearMap.range (LinearMap.id : V →ₗ[K] V)) = 1 at hr
      rw [LinearMap.range_id, finrank_top] at hr
      omega
  rw [htr]
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral T))
    (monic_X.mul (monic_X_sub_C c)) hdiv
  simpa only [natDegree_mul (X_ne_zero (R := K)) (X_sub_C_ne_zero c), natDegree_X,
    natDegree_X_sub_C] using hdeg

end Module.End
