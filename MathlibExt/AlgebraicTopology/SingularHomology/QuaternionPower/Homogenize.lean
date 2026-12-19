/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.QuaternionPower.Degree
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# A homogeneous deformation of quaternion-valued word sums
-/

public noncomputable section
open Metric NormedSpace
open scoped Quaternion
namespace AlgebraicTopology.QuaternionPower
variable (n : ℕ) (a b : ℕ → ℍ) (c : ℍ)

@[expose] def monic (x : ℍ) := x^n + (∑ j ∈ Finset.range n, a j * x^j * b j) + c

@[expose] def homogeneous (t : ℝ) (x : ℍ) := x^n +
  (∑ j ∈ Finset.range n, (t^(n-j)) • (a j * x^j * b j)) + t^n • c

lemma at_zero (hn : 0 < n) (x : ℍ) : homogeneous n a b c 0 x = x^n := by
  unfold homogeneous; rw [Finset.sum_eq_zero, zero_pow hn.ne', zero_smul, add_zero, add_zero]
  intro j hj; rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), zero_smul]

lemma at_one (x : ℍ) : homogeneous n a b c 1 x = monic n a b c x := by simp [homogeneous, monic]

/-- **Real homogenization preserves the order of both quaternion coefficients.**
Let $P(x)=x^n+\sum_{j<n}a_jx^jb_j+c$, with real quaternions as coefficients. Its real
homogenization $Q(t,x)=x^n+\sum_{j<n}t^{n-j}a_jx^jb_j+t^nc$ satisfies
$Q(t,tx)=t^nP(x)$ for every real $t$ and quaternion $x$.

Source: Derived here for the root problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 10(c), printed p. 292. -/
lemma rescale (t : ℝ) (x : ℍ) : homogeneous n a b c t (t • x) = t^n • monic n a b c x := by
  unfold homogeneous monic; rw [smul_add, smul_add, Finset.smul_sum, smul_pow]; congr 2
  apply Finset.sum_congr rfl; intro j hj
  rw [smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range.mp hj).le]

lemma nonzero_slice (hn : 0 < n) (h : ∀ x, monic n a b c x ≠ 0) (t : ℝ)
    (u : sphere (0 : ℍ) 1) : homogeneous n a b c t ((1-t) • (u : ℍ)) ≠ 0 := by
  by_cases ht : t = 0
  · subst t; rw [at_zero _ _ _ _ hn, sub_zero, one_smul]
    exact pow_ne_zero _ (ne_zero_of_mem_unit_sphere u)
  · let y := t⁻¹ • ((1-t) • (u : ℍ))
    have hy : t • y = (1-t) • (u : ℍ) := smul_inv_smul₀ ht _
    rw [← hy, rescale]; exact smul_ne_zero (pow_ne_zero _ ht) (h y)

end AlgebraicTopology.QuaternionPower
