/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.ThreeSumHashingModulus

/-!
# Tests for the choice of a hashing modulus

The expected colliding pairs and heavy elements are worked out by hand from the residues. The
last tests apply both parts of the two-stage statement to concrete sets, showing that its
hypotheses can hold, and check that its bounds rule out some choices of `p` and of `q`.
-/

open Finset

namespace Cslib.Algorithms.Lean.ThreeSum

-- Modulo 2 the even elements 0, 2, 4 collide in all six ordered pairs; 1 collides with nothing.
example : collidingPairs {0, 1, 2, 4} 2 = {(0, 2), (2, 0), (0, 4), (4, 0), (2, 4), (4, 2)} := by
  decide

-- The heavy elements are the three even ones.
example : heavyElements {0, 1, 2, 4} 2 = {0, 2, 4} := by
  decide

-- Negative elements: -3, 2 and 7 are all congruent to 2 modulo 5, and 4 is alone.
example : heavyElements {-3, 2, 4, 7} 5 = {-3, 2, 7} := by
  decide

-- The pairs are ordered: one unordered collision gives two colliding pairs and two heavy elements.
example : #(collidingPairs {1, 8} 7) = 2 ∧ #(heavyElements {1, 8} 7) = 2 := by
  decide

-- Three elements in one class give six colliding pairs but only three heavy elements.
example : #(collidingPairs {0, 3, 6, 7} 3) = 6 ∧ #(heavyElements {0, 3, 6, 7} 3) = 3 := by
  decide

-- An element does not collide with itself: a singleton has no colliding pair and no heavy element.
example : collidingPairs {5} 1 = ∅ ∧ heavyElements {5} 1 = ∅ := by
  decide

-- Modulo 1 every ordered pair of distinct elements collides.
example : #(collidingPairs {0, 1, 2} 1) = 6 := by
  decide

-- Modulo 0 congruence is equality, so nothing collides.
example : collidingPairs {0, 1, 2} 0 = ∅ ∧ heavyElements {0, 1, 2} 0 = ∅ := by
  decide

/-! ### The two-stage statement on a concrete instance

With `Q = {2, 3, 5, 7, 11}`, `n = 1` and `Λ = 1`, the hypothesis `18 n Λ² ≤ |Q|²` reads
`18 ≤ 25`. In `{0, 4}`, `{0, 1, 2}` and `{0, 7}` each nonzero difference is `±1`, `±2`, `±4` or
`±7`, divisible by at most one element of `Q`. -/

-- Both parts: the first stage gives `p`, and the second completes it with some `q`.
example :
    ∃ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), ∃ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ),
      ∀ S ∈ [({0, 4} : Finset ℤ), {0, 1, 2}, {0, 7}],
        #(collidingPairs S (p * q)) * #({2, 3, 5, 7, 11} : Finset ℕ) ^ 2 ≤ 9 * 1 ^ 2 * #S ^ 2 ∧
          2 * 1 * #(heavyElements S (p * q)) ≤ #S ^ 2 := by
  obtain ⟨⟨p, hp, hfirst⟩, hsecond⟩ :=
    exists_hashing_modulus_two_stage (Q := {2, 3, 5, 7, 11}) (n := 1) (Λ := 1)
      (S₁ := {0, 4}) (S₂ := {0, 1, 2}) (S₃ := {0, 7}) (by decide) (by decide) (by decide)
  obtain ⟨q, hq, hbounds⟩ := hsecond p hp hfirst
  exact ⟨p, hp, q, hq, hbounds⟩

-- The second part for `p = 2`, which passes the first stage: modulo `2` the three sets have `2`,
-- `2` and `0` colliding pairs, and `2 · 5 ≤ 3 · 4` and `2 · 5 ≤ 3 · 9`. Some `q ∈ Q` completes
-- it, though `q = 2` does not (next test).
example :
    ∃ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), ∀ S ∈ [({0, 4} : Finset ℤ), {0, 1, 2}, {0, 7}],
      #(collidingPairs S (2 * q)) * #({2, 3, 5, 7, 11} : Finset ℕ) ^ 2 ≤ 9 * 1 ^ 2 * #S ^ 2 ∧
        2 * 1 * #(heavyElements S (2 * q)) ≤ #S ^ 2 :=
  (exists_hashing_modulus_two_stage (Q := {2, 3, 5, 7, 11}) (n := 1) (Λ := 1)
    (S₁ := {0, 4}) (S₂ := {0, 1, 2}) (S₃ := {0, 7}) (by decide) (by decide) (by decide)).2 2
    (by decide) (by decide)

-- The second stage must choose: `q = 2` after `p = 2` gives `M = 4`, which divides the difference
-- `4` of `{0, 4}`, and the two colliding pairs exceed the bound: `2 · 25 > 9 · 1 · 4`.
example :
    ¬ #(collidingPairs {0, 4} (2 * 2)) * #({2, 3, 5, 7, 11} : Finset ℕ) ^ 2 ≤
      9 * 1 ^ 2 * #({0, 4} : Finset ℤ) ^ 2 := by
  decide

-- The first stage must choose too. With `Q = {2, 5, 7, 11, 13}` and `Λ = 1`, the set
-- `{0, 2, 4, 6}` satisfies the divisor bound, as its differences `±2`, `±4`, `±6` are divisible by
-- `2` alone, but all `12` of its ordered pairs collide modulo `p = 2`: `12 · 5 > 3 · 1 · 16`.
example :
    (∀ x ∈ ({0, 2, 4, 6} : Finset ℤ), ∀ y ∈ ({0, 2, 4, 6} : Finset ℤ), x ≠ y →
        #{r ∈ ({2, 5, 7, 11, 13} : Finset ℕ) | ((r : ℕ) : ℤ) ∣ x - y} ≤ 1) ∧
      ¬ #(collidingPairs {0, 2, 4, 6} 2) * #({2, 5, 7, 11, 13} : Finset ℕ) ≤
        3 * 1 * #({0, 2, 4, 6} : Finset ℤ) ^ 2 := by
  decide

-- The pair form, on the same instance.
example :
    ∃ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), ∃ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ),
      ∀ S ∈ [({0, 4} : Finset ℤ), {0, 1, 2}, {0, 7}],
        #(collidingPairs S (p * q)) * #({2, 3, 5, 7, 11} : Finset ℕ) ^ 2 ≤ 9 * 1 ^ 2 * #S ^ 2 ∧
          2 * 1 * #(heavyElements S (p * q)) ≤ #S ^ 2 :=
  exists_hashing_modulus_few_heavy (by decide) (by decide) (by decide)

-- The hypothesis `Q.Nonempty` is needed: for `Q = ∅` and `Λ = 0` the other two hypotheses hold
-- (here with `n = 1` and three copies of `{0, 1}`), but no `p ∈ Q` exists.
example :
    18 * 1 * 0 ^ 2 ≤ #(∅ : Finset ℕ) ^ 2 ∧
      (∀ S ∈ [({0, 1} : Finset ℤ), {0, 1}, {0, 1}], ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        #{r ∈ (∅ : Finset ℕ) | ((r : ℕ) : ℤ) ∣ x - y} ≤ 0) ∧
      ¬ ∃ p ∈ (∅ : Finset ℕ), ∃ q ∈ (∅ : Finset ℕ),
        ∀ S ∈ [({0, 1} : Finset ℤ), {0, 1}, {0, 1}],
          #(collidingPairs S (p * q)) * #(∅ : Finset ℕ) ^ 2 ≤ 9 * 0 ^ 2 * #S ^ 2 ∧
            2 * 1 * #(heavyElements S (p * q)) ≤ #S ^ 2 := by
  simp

end Cslib.Algorithms.Lean.ThreeSum
