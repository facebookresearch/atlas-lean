/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.LocalGlobalReducedTraceSets

/-!
# Tests for the real reduced-trace sets and the local-global principle for $S_{a,b}$
-/

set_option autoImplicit false

@[expose] public section

namespace LocalGlobalReducedTraceSetsTest

open QuaternionAlgebra

/-- For Hamilton's quaternions over $\mathbb{R}$, $S_{-1,-1}(\mathbb{R}) = [-2, 2]$. -/
example : reducedTraceSet ℝ (-1) (-1) = Set.Icc (-2) 2 :=
  reducedTraceSet_real_eq_Icc (by norm_num) (by norm_num)

/-- So $3 \notin S_{-1,-1}(\mathbb{R})$. -/
example : (3 : ℝ) ∉ reducedTraceSet ℝ (-1) (-1) := by
  rw [reducedTraceSet_real_eq_Icc (by norm_num) (by norm_num)]
  norm_num

/-- For the split algebra $H_{1,-1}$, $S_{1,-1}(\mathbb{R}) = \mathbb{R}$. -/
example : (100 : ℝ) ∈ reducedTraceSet ℝ 1 (-1) := by
  rw [reducedTraceSet_real_eq_univ (by norm_num) (by norm_num) (Or.inl one_pos)]
  trivial

/-- $1 \in S_{-1,-1}$: $(1/2)^2 + 3 \cdot (1/2)^2 = 1$. -/
example : (1 : ℚ) ∈ reducedTraceSet ℚ (-1) (-1) :=
  ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num⟩

/-- By Fact (e), $3 \notin S_{-1,-1}$, since $\infty \in \Delta_{-1,-1}$ and $3 \notin [-2, 2]$. -/
example : (3 : ℚ) ∉ reducedTraceSet ℚ (-1) (-1) := by
  rw [Rat.mem_reducedTraceSet_iff (by norm_num) (by norm_num)]
  rintro ⟨h, -⟩
  have := h ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- $\pm 2 \in S_{a,b}$ over every field. -/
example : (2 : ℚ) ∈ reducedTraceSet ℚ 5 7 ∧ (-2 : ℚ) ∈ reducedTraceSet ℚ 5 7 :=
  ⟨two_mem_reducedTraceSet 5 7, neg_two_mem_reducedTraceSet 5 7⟩

#check @QuaternionAlgebra.two_mem_reducedTraceSet
#check @QuaternionAlgebra.neg_two_mem_reducedTraceSet
#check @QuaternionAlgebra.mem_reducedTraceSet_iff_exists_ternary
#check @QuaternionAlgebra.reducedTraceSet_real_eq_univ
#check @QuaternionAlgebra.reducedTraceSet_real_eq_Icc
#check @Rat.mem_reducedTraceSet_iff_forall_local
#check @Rat.mem_reducedTraceSet_iff

end LocalGlobalReducedTraceSetsTest
