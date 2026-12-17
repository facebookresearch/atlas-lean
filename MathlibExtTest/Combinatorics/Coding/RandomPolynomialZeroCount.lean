/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.RandomPolynomialZeroCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open MvPolynomial Finset MathlibExt.Combinatorics.Coding.RandomPolynomial

namespace MathlibExtTest.Combinatorics.Coding.RandomPolynomialZeroCount

private abbrev F := ZMod 3
private abbrev P := MvPolynomial (Fin 2) F

/-- **Affine versus quadratic variance over three elements.** For a uniformly chosen
bivariate polynomial of exact degree one or two over $\mathbb F_3$, the mean root count
is three. Every degree-one polynomial has three roots; at degree two the variance is two.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (mean and a variance diagnostic). -/
public theorem two_variable_moments :
    (∀ f ∈ ensemble (ZMod 3) 2 1, rootCount f = 3) ∧
      (∑ f ∈ ensemble (ZMod 3) 2 2, (rootCount f : ℚ)) / (ensemble (ZMod 3) 2 2).card = 3 ∧
      (∑ f ∈ ensemble (ZMod 3) 2 2, ((rootCount f : ℚ) - 3) ^ 2) /
        ((ensemble (ZMod 3) 2 2).card : ℚ) = 2 := by
  refine ⟨fun f hf ↦ ?_, ?_, ?_⟩
  · simpa only [ZMod.card, show (3 : ℕ) ^ (2 - 1) = 3 by decide] using
      rootCount_affine (by decide : 0 < 2) f ((mem_ensemble _).mp hf)
  · have h := exact_degree_mean (ZMod 3) (by decide : 0 < 2) (by decide : 0 < 2)
    norm_num only [ZMod.card, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    exact h
  · have h := exact_degree_variance (ZMod 3) (by decide : 0 < 2) (by decide : 2 ≤ 2)
    norm_num [ZMod.card] at h
    exact h

-- Not just homogeneous quadratics: X₀²+1 has no roots and X₀²+X₀ has six.
-- Both belong to the very same exact-degree ensemble.
example : let f := ((X 0 : P) ^ 2 + 1)
    let g := ((X 0 : P) ^ 2 + X 0)
    f ∈ ensemble F 2 2 ∧ g ∈ ensemble F 2 2 ∧ rootCount f = 0 ∧ rootCount g = 6 := by
  intro f g
  have h₁ : f.totalDegree = 2 := by
    rw [show f = _ from rfl, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    rw [totalDegree_X_pow, totalDegree_one]; decide
  have h₂ : g.totalDegree = 2 := by
    rw [show g = _ from rfl, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    rw [totalDegree_X_pow, totalDegree_X]; decide
  refine ⟨(mem_ensemble _).mpr h₁, (mem_ensemble _).mpr h₂, ?_, ?_⟩ <;>
    simp only [rootCount, f, g, map_add, map_pow, eval_X, map_one] <;> decide +kernel

end MathlibExtTest.Combinatorics.Coding.RandomPolynomialZeroCount
