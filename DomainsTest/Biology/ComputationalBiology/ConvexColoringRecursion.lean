/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ConvexColoringRecursion
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Ring

/-!
# Tests for the generating-function recursion for convex colorings of rooted trees

The star with three leaves, rooted at its center, is a phylogenetic tree whose root has
out-degree three. Its leaves have `F = x`, `G = H = 0`, and the recursion gives
`H = x³`, `G = 3x³` and `F = x + 3x²` at the root: one coloring with a single color, three with
two colors in which the root joins two leaves, and one with three colors leaving the root
uncolored. So the three leaves have `1 + 3 + 1 = 5` convex colorings. For binary trees the root
counts are the binomial coefficients of the companion article.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
open WantedExt.Biology.ConvexColoringRecursionWanted

namespace DomainsTest.Biology.ComputationalBiology.ConvexColoringRecursion

/-- The star with center `0` and leaves `1`, `2`, `3`, rooted at its center. -/
def star : RootedTree 4 := ⟨SimpleGraph.starGraph 0, 0, SimpleGraph.isTree_starGraph 0⟩

theorem star_dist (u : Fin 4) : star.graph.dist star.root u = if u = 0 then 0 else 1 := by
  split_ifs with h
  · subst h
    exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 (SimpleGraph.starGraph_center_adj (Ne.symm h))

theorem star_child (v u : Fin 4) : Child star v u ↔ v = 0 ∧ u ≠ 0 := by
  unfold Child
  rw [star_dist, star_dist]
  change (SimpleGraph.starGraph (0 : Fin 4)).Adj v u ∧ _ ↔ _
  rw [SimpleGraph.starGraph_adj]
  fin_cases v <;> fin_cases u <;> simp

theorem star_children_root : children star 0 = {1, 2, 3} := by
  ext u
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, star_child]
  fin_cases u <;> simp

theorem star_children_leaf {u : Fin 4} (hu : u ≠ 0) : children star u = ∅ := by
  ext w
  simp [children, star_child, hu]

theorem star_isPhylogenetic : IsPhylogenetic star := by
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [star_children_root]
    exact Or.inr (by decide)
  · rw [star_children_leaf hv]
    exact Or.inl rfl

theorem divX_X' : divX (X : ℕ[X]) = 1 := by
  simpa using divX_X_pow (R := ℕ) (n := 1)

/-- The leaves of the star: `F = x`, `G = H = 0`. -/
theorem star_leaf {u : Fin 4} (hu : u ≠ 0) : F star u = X ∧ G star u = 0 ∧ H star u = 0 :=
  (generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic).2.2.2.1 u
    (star_children_leaf hu)

theorem star_two_le : 2 ≤ (children star 0).card := by
  rw [star_children_root]
  decide

theorem star_ne_zero {u : Fin 4} (hu : u ∈ ({1, 2, 3} : Finset (Fin 4))) : u ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> decide

theorem star_FH {u : Fin 4} (hu : u ∈ ({1, 2, 3} : Finset (Fin 4))) : F star u + H star u = X := by
  rw [(star_leaf (star_ne_zero hu)).1, (star_leaf (star_ne_zero hu)).2.2, add_zero]

theorem star_FG {u : Fin 4} (hu : u ∈ ({1, 2, 3} : Finset (Fin 4))) : F star u + G star u = X := by
  rw [(star_leaf (star_ne_zero hu)).1, (star_leaf (star_ne_zero hu)).2.1, add_zero]

/-- At the root, the uncolored root: `H = x³`. -/
theorem star_H : H star 0 = X ^ 3 := by
  rw [(generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic).2.2.2.2.1 0
    star_two_le, star_children_root, Finset.prod_congr rfl fun u hu => star_FH hu,
    Finset.prod_const]
  rfl

/-- At the root, the root sharing its color with exactly one leaf: `G = 3x³`. -/
theorem star_G : G star 0 = 3 * X ^ 3 := by
  rw [(generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic).2.2.2.2.2.1 0
    star_two_le, star_children_root]
  rw [Finset.sum_congr rfl fun u hu => by
    rw [star_FG hu, Finset.prod_congr rfl fun w hw => star_FH (Finset.mem_of_mem_erase hw),
      Finset.prod_const, Finset.card_erase_of_mem hu]]
  rw [Finset.sum_const, nsmul_eq_mul]
  norm_num
  ring

/-- At the root, the root sharing its color with at least two leaves: `F = x + 3x²`. -/
theorem star_F : F star 0 = X + 3 * X ^ 2 := by
  have h := (generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic).2.2.2.2.2.2.1
    0 star_two_le
  rw [star_children_root, star_H, star_G, Finset.prod_congr rfl fun u hu => by
    rw [star_FH hu, star_FG hu, divX_X'], Finset.prod_const] at h
  have key : F star 0 + (X * X ^ 3 + 3 * X ^ 3) = X + 3 * X ^ 2 + (X * X ^ 3 + 3 * X ^ 3) := by
    calc F star 0 + (X * X ^ 3 + 3 * X ^ 3) = F star 0 + X * X ^ 3 + 3 * X ^ 3 := by ring
      _ = X * (X + 1) ^ ({1, 2, 3} : Finset (Fin 4)).card := h
      _ = X + 3 * X ^ 2 + (X * X ^ 3 + 3 * X ^ 3) := by
        rw [show ({1, 2, 3} : Finset (Fin 4)).card = 3 by rfl]
        ring
  exact add_right_cancel key

/-- The coefficients are the counts, with no coloring without colors, and `x` divides
`F + G`. -/
example : fCount star 0 1 = 1 ∧ fCount star 0 2 = 3 ∧ gCount star 0 3 = 3 ∧
    hCount star 0 3 = 1 ∧ fCount star 0 0 = 0 ∧ gCount star 0 0 = 0 ∧ hCount star 0 0 = 0 ∧
    X * (F star 0 + G star 0).divX = F star 0 + G star 0 := by
  have h := generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.2.2.1 0⟩
  · rw [← (h.1 0 1).1, star_F]
    simp [coeff_X]
  · rw [← (h.1 0 2).1, star_F]
    simp [coeff_X]
  · rw [← (h.1 0 3).2.1, star_G]
    simp
  · rw [← (h.1 0 3).2.2, star_H]
    simp
  · rw [← (h.1 0 0).1]
    exact (h.2.1 0).1
  · rw [← (h.1 0 0).2.1]
    exact (h.2.1 0).2.1
  · rw [← (h.1 0 0).2.2]
    exact (h.2.1 0).2.2

/-- The three leaves of the star have three convex colorings with two colors and five in all:
every partition of them is convex. -/
example : leafColoringCount star star.root 2 = 3 ∧ leafColoringTotal star = 5 := by
  have h := generatingFunction_recursion_and_root_count 4 star star_isPhylogenetic
  refine ⟨?_, ?_⟩
  · rw [h.2.2.2.2.2.2.2.1 2 (by decide)]
    change fCount star 0 2 + hCount star 0 2 = 3
    rw [← (h.1 0 2).1, ← (h.1 0 2).2.2, star_F, star_H]
    simp [coeff_X]
  · rw [h.2.2.2.2.2.2.2.2.1]
    change (F star 0).eval 1 + (H star 0).eval 1 = 5
    rw [star_F, star_H]
    simp

/-- For a realization of a binary drawing with `N` distinctly labeled leaves, the root counts
`f_k + h_k` are the binomial coefficients `C(2N-k-1, k-1)` and `F(1) + H(1)` is the Fibonacci
number `F_{2N-1}`. -/
example {n : ℕ} (T : RootedTree n) (hT : IsPhylogenetic T) {α : Type} [DecidableEq α]
    (t : PlaneTree α) (e : Vert t ≃ Fin n) (hnd : t.leaves.Nodup) (hrep : RepresentsBinary t T e)
    (N : ℕ) (hN : (leafFinset t).card = N) (hN1 : 1 ≤ N) :
    (∀ k, 1 ≤ k → k ≤ N → fCount T T.root k + hCount T T.root k = (2 * N - k - 1).choose (k - 1))
      ∧ (F T T.root).eval 1 + (H T T.root).eval 1 = Nat.fib (2 * N - 1) := by
  have h := (generatingFunction_recursion_and_root_count n T hT).2.2.2.2.2.2.2.2.2 α t e hnd hrep
  have hc := convexColoringCount_eq_choose_and_total_eq_fib t N hnd hN hN1
  exact ⟨fun k hk1 hkN => (h.1 k hk1).symm.trans (hc.1 k hk1 hkN), h.2.symm.trans hc.2⟩

end DomainsTest.Biology.ComputationalBiology.ConvexColoringRecursion
