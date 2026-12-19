/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The quaternion group is not a semidirect product of proper subgroups

The quaternion group `Q = QuaternionGroup 2` of order `8` has no subgroups `N ≠ Q` and `K ≠ Q`
with `N` normal, `NK = Q` and `N ∩ K = {1}`.

Every element `g ≠ 1` of `Q` is the central involution `a 2` or squares to it, so every
nontrivial subgroup of `Q` contains `a 2`. If `N` and `K` are both nontrivial, `a 2` lies in
`N ∩ K`. If `N` is trivial, `NK = K`, so `K = Q`; if `K` is trivial, `N = Q`.

## Main results

* `QuaternionGroup.not_exists_semidirect_proper`

## References

* K. Conrad, *Semidirect products*, Example 11.2, p. 23,
  https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf.
* J. S. Milne, *Group Theory*, version 4.01 (2025), Example 3.9(c), p. 47, and Exercise 3-1,
  p. 54, https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace QuaternionGroup

open scoped Pointwise

/-- Every nontrivial subgroup of the quaternion group of order `8` contains the central
involution `a 2`. -/
theorem a_two_mem_of_ne_bot {H : Subgroup (QuaternionGroup 2)} (hH : H ≠ ⊥) : a 2 ∈ H := by
  obtain ⟨g, hg, hg1⟩ := (H.bot_or_exists_ne_one).resolve_left hH
  have key : ∀ g : QuaternionGroup 2, g ≠ 1 → g = a 2 ∨ g ^ 2 = a 2 := by decide
  rcases key g hg1 with h | h
  · exact h ▸ hg
  · exact h ▸ H.pow_mem hg 2

/-- **The quaternion group is not a semidirect product of proper subgroups.** There are no
subgroups `N ≠ Q` and `K ≠ Q` of the quaternion group `Q` of order `8` with `N` normal in `Q`,
`NK = Q` and `N ∩ K = {1}`.

Source: K. Conrad, *Semidirect products*, Example 11.2, p. 23; J. S. Milne, *Group Theory*,
version 4.01 (2025), Example 3.9(c), p. 47, Exercise 3-1, p. 54, and its solution, p. 127. The
proof is derived here. -/
theorem not_exists_semidirect_proper :
    ¬ ∃ N K : Subgroup (QuaternionGroup 2), N.Normal ∧ N ≠ ⊤ ∧ K ≠ ⊤ ∧
      (N : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2)) = Set.univ ∧ N ⊓ K = ⊥ := by
  rintro ⟨N, K, -, hN, hK, hprod, hinf⟩
  by_cases hNb : N = ⊥
  · subst hNb
    apply hK
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (hprod ▸ Set.mem_univ g)
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
    simpa [hx] using hy
  by_cases hKb : K = ⊥
  · subst hKb
    apply hN
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (hprod ▸ Set.mem_univ g)
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hy
    simpa [hy] using hx
  have h2 : a 2 ∈ N ⊓ K := ⟨a_two_mem_of_ne_bot hNb, a_two_mem_of_ne_bot hKb⟩
  rw [hinf, Subgroup.mem_bot] at h2
  exact absurd h2 (by decide)

end QuaternionGroup
