/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexWeightLcm

/-!
# Reflexivity of a weighted projective space simplex in support form

For a nonempty tuple of pairwise distinct positive weights and positive multiplicities,
the simplex of the expanded list is reflexive exactly when the least common multiple of
its support weights divides one plus the multiplicity-weighted sum. This follows by applying
the per-entry reflexivity criterion and using that repeating a weight does not change
which integers are common multiples.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus,
  *The Integer Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24
  (2024), Article A60, pp. 1–59, Theorem 1, p. 4.
* Heinke Conrads, *Weighted projective spaces and reflexive simplices*, Manuscripta Mathematica
  107 (2002), no. 2, pp. 215–227 (the per-coordinate criterion cited in Theorem 1 above).
* `MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive` provides the list criterion
  `isReflexive_weightedSimplexList_iff` and the expansion lemmas `mem_expandSupport` and
  `sum_expandSupport`.
-/

namespace MetaMathlibExt

/-- **Reflexivity criterion in support form.** Let $d \ge 1$, let $r_1, \dots, r_d$ be pairwise
distinct natural numbers with $r_i \ge 1$, and let $x_1, \dots, x_d$ be natural numbers with
$x_i \ge 1$. Let $q = (r_1^{x_1}, \dots, r_d^{x_d})$ be the weight vector in which each $r_i$ is
repeated $x_i$ times, in this order. The weighted projective simplex with weights $q$ is
reflexive if and only if $\operatorname{lcm}(r_1, \dots, r_d)$ divides
$1 + \sum_{i=1}^d x_i r_i$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 1. -/
public theorem reflexive_support_iff_lcm_dvd {d : ℕ} (r x : Fin d → ℕ)
    (hvalid : ValidSupport r x) :
    IsReflexive (weightedSimplexList (expandSupport r x)) ↔
      weightLcm (List.ofFn r) ∣ 1 + ∑ i, x i * r i := by
  obtain ⟨-, -, hr, hx⟩ := hvalid
  have hsupport {a : ℕ} (ha : a ∈ expandSupport r x) : ∃ i, r i = a := by
    rw [expandSupport] at ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i, (List.mem_replicate.mp hal).2.symm⟩
  have hpositive : ∀ a ∈ expandSupport r x, 1 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := hsupport ha
    exact hr i
  rw [isReflexive_weightedSimplexList_iff _ hpositive, sum_expandSupport,
    weightLcm_eq_multiset_lcm, Multiset.lcm_dvd]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact h (r i) (mem_expandSupport (Nat.one_le_iff_ne_zero.mp (hx i)))
  · intro h a ha
    exact h a (hsupport ha)

end MetaMathlibExt
