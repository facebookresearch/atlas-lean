/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Classification
import Mathlib.Tactic

/-!
# Proper dense inclusions need not preserve the topological group type
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalSlope

private lemma irr_double : Irrational (2 * Real.sqrt 2) := by
  simpa using irrational_sqrt_two.intCast_mul (m := 2) (by decide)

private lemma double_columns {m n p q : ℤ}
    (h : ((m : ℝ) + n * Real.sqrt 2) * (2 * Real.sqrt 2) = p + q * Real.sqrt 2) :
    p = 4*n ∧ q = 2*m := by
  have eq : value (Real.sqrt 2) (p,q) = value (Real.sqrt 2) (4*n,2*m) := by
    rw [value_read,value_read]; push_cast
    linear_combination -h + (2*(n : ℝ))*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  exact Prod.ext_iff.mp (injective_value irrational_sqrt_two eq)

/-- **Doubling the second generator can change the topological group type.**
The subgroup $\mathbb Z+2\sqrt2\mathbb Z$ is a proper dense subgroup of
$\mathbb Z+\sqrt2\mathbb Z$. The two real subgroups are abstractly additively isomorphic
but not isomorphic as topological additive groups with their induced topologies.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem doubled_root :
    let a := Real.sqrt 2
    groupAt (2*a) < groupAt a ∧ Dense (groupAt (2*a) : Set ℝ) ∧
    Nonempty (groupAt (2*a) ≃+ groupAt a) ∧
    IsEmpty (ContinuousAddEquiv (groupAt (2*a)) (groupAt a)) := by
  intro a
  have le : groupAt (2*a) ≤ groupAt a := by
    rintro _ ⟨⟨i,j⟩,rfl⟩; exact ⟨(i,2*j),by simp [value_read]; ring⟩
  refine ⟨lt_of_le_of_ne le ?_,dense_group irr_double,
    ⟨(coordinates irr_double).symm.trans (coordinates irrational_sqrt_two)⟩,⟨?_⟩⟩
  · intro eq; have mem : a ∈ groupAt a := ⟨(0,1),by simp [value_read]⟩
    rw [← eq] at mem; obtain ⟨⟨i,j⟩,h⟩ := mem
    have e : value a (i,2*j) = value a (0,1) := by
      simp [value_read] at h ⊢; linear_combination h
    have k : 2*j = 1 := congrArg Prod.snd (injective_value irrational_sqrt_two e); omega
  · intro iso; obtain ⟨m,n,p,q,det,eq⟩ := (slope_iff irr_double irrational_sqrt_two).mp ⟨iso⟩
    have e := (eq_div_iff (scale_nonzero irrational_sqrt_two (Int.isUnit_iff.mpr det))).mp eq
    obtain ⟨rfl,rfl⟩ := double_columns ((mul_comm ..).trans e)
    have even : Even (m*(2*m)-n*(4*n)) := ⟨m*m-2*n*n,by ring⟩
    rcases det with h|h <;> rw [h] at even <;> norm_num at even

end Topology.IrrationalSlope
