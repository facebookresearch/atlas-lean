/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.L1Norm

/-!
# Degree stability under small l1-perturbations

Monic polynomials within `l1Norm`-distance one of each other have equal
natural degree. This is the degree half of a root-continuity statement; the
root-matching half (producing an `IsClosestConjugate` pair) is not proved here.
-/

@[expose] public section

namespace Polynomial

variable {K : Type*} [Ring K] [Nontrivial K]

omit [Nontrivial K] in
/-- **The L1 norm of a difference is symmetric.** Let $K$ be a ring and $v$ a real-valued
absolute value on $K$. For all $f, g \in K[x]$, the L1 norms of $f - g$ and $g - f$ with respect
to $v$ are equal. -/
private theorem l1Norm_sub_comm (v : AbsoluteValue K ℝ) (f g : Polynomial K) :
    l1Norm v (f - g) = l1Norm v (g - f) := by
  rw [← neg_sub, l1Norm_def, l1Norm_def, support_neg]
  simp only [coeff_neg, map_neg_eq_map]

/-- Let $K$ be a nontrivial ring and $v$ a real-valued absolute value on $K$. If $f \in K[x]$ is
monic, $g \in K[x]$ is arbitrary, and the L1 norm of $f - g$ with respect to $v$ is strictly less
than $1$, then the degree of $f$ is at most the degree of $g$. -/
private theorem natDegree_le_of_monic_of_l1Norm_sub_lt_one (v : AbsoluteValue K ℝ)
    {f g : Polynomial K} (hf : f.Monic) (h : l1Norm v (f - g) < 1) :
    f.natDegree ≤ g.natDegree := by
  by_contra hle
  push Not at hle
  have hmonic : (f - g).Monic := (leadingCoeff_sub_of_degree_lt (degree_lt_degree hle)).trans hf
  exact (one_le_l1Norm_of_monic v (f - g) hmonic).not_gt h

/-- **Monic polynomials close in L1 norm have the same degree.** Let $K$ be a nontrivial ring
and $v$ a real-valued absolute value on $K$. If $f, g \in K[x]$ are monic and the L1 norm of
$f - g$ with respect to $v$ is strictly less than $1$, then $f$ and $g$ have the same degree. -/
theorem natDegree_eq_of_monic_of_l1Norm_sub_lt_one (v : AbsoluteValue K ℝ)
    {f g : Polynomial K} (hf : f.Monic) (hg : g.Monic)
    (h : l1Norm v (f - g) < 1) : f.natDegree = g.natDegree := by
  exact le_antisymm (natDegree_le_of_monic_of_l1Norm_sub_lt_one v hf h)
    (natDegree_le_of_monic_of_l1Norm_sub_lt_one v hg (by rwa [l1Norm_sub_comm]))

end Polynomial
