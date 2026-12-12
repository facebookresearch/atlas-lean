/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.LocalizedTuran
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph Finset

-- A K₄ and a triangle share their edge 01. Edge 45 is pendant. The shared edge must
-- receive the weight for the larger clique, not the arbitrarily chosen triangle.
private abbrev mixed := SimpleGraph.fromRel (fun i j : Fin 6 =>
  (i < 4 ∧ j < 4) ∨ (i < 2 ∧ j = 4) ∨ (i = 4 ∧ j = 5))

example : mixed.edgeCliqueOrder s(0, 1) = 4 ∧ mixed.edgeCliqueOrder s(0, 4) = 3 ∧
    mixed.edgeCliqueOrder s(4, 5) = 2 := by decide +kernel

private abbrev sizes : Finset ℕ := {2, 3, 4}

private lemma mixed_sizes : ∀ e ∈ mixed.edgeFinset, mixed.edgeCliqueOrder e ∈ sizes := by
  decide +kernel

private lemma mixed_twos : (mixed.edgeFinset.filter (mixed.edgeCliqueOrder · = 2)).card = 1 := by
  decide +kernel

private lemma mixed_threes : (mixed.edgeFinset.filter (mixed.edgeCliqueOrder · = 3)).card = 2 := by
  decide +kernel

private lemma mixed_fours : (mixed.edgeFinset.filter (mixed.edgeCliqueOrder · = 4)).card = 6 := by
  decide +kernel

-- Six edges have order four, two have order three and one has order two. Their local sum
-- is 13, whereas giving all nine edges the global clique weight 4/3 gives only 12.
example : (∑ e ∈ mixed.edgeFinset,
    (mixed.edgeCliqueOrder e : ℝ) / (mixed.edgeCliqueOrder e - 1 : ℝ)) = 13 := by
  let f (k : ℕ) : ℝ := k / ((k : ℝ) - 1)
  change ∑ e ∈ mixed.edgeFinset, f (mixed.edgeCliqueOrder e) = 13
  rw [← sum_fiberwise_of_maps_to' mixed_sizes f]
  simp only [sum_const, nsmul_eq_mul, sizes, sum_insert (show 2 ∉ ({3, 4} : Finset ℕ) by decide),
    sum_insert (show 3 ∉ ({4} : Finset ℕ) by decide), sum_singleton, mixed_twos, mixed_threes,
    mixed_fours, f]; norm_num

-- All complete equipartite graphs with at least two nonempty parts attain the bound.
example {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    let G := completeEquipartiteGraph r t
    (∑ e ∈ G.edgeFinset, (G.edgeCliqueOrder e : ℝ) / (G.edgeCliqueOrder e - 1 : ℝ)) =
      ((r * t : ℕ) : ℝ) ^ 2 / 2 := by
  let G := completeEquipartiteGraph r t
  have edge : G ≠ ⊥ := fun e => by
    have := completeEquipartiteGraph_eq_bot_iff.mp e; omega
  have size (v : Fin r × Fin t) : (univ.filter fun i => ¬G.Adj v i).card = t := by
    have eq : (univ.filter fun i => ¬G.Adj v i) = ({v.1} : Finset _) ×ˢ univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, G,
        completeEquipartiteGraph_adj, not_not, and_true, eq_comm]
    simp [eq]
  simpa only [Fintype.card_prod, Fintype.card_fin] using G.localized_turan_eq_iff.mpr
    (Or.inr ⟨edge, completeEquipartiteGraph.isCompleteMultipartite,
      fun u v => (size u).trans (size v).symm⟩)

-- Being complete multipartite without balance is not enough for equality.
private abbrev unequal : SimpleGraph (Fin 6) := SimpleGraph.fromRel
  (fun i j => (i < 2 ∧ 2 ≤ j) ∨ (j < 2 ∧ 2 ≤ i))

example : let G := unequal
    (∑ e ∈ G.edgeFinset, (G.edgeCliqueOrder e : ℝ) / (G.edgeCliqueOrder e - 1 : ℝ)) < 18 := by
  let G := unequal
  have strict := lt_of_le_of_ne G.localized_turan (fun eq => by
    have h := ((G.localized_turan_eq_iff.mp eq).resolve_left (not_isEmpty_of_nonempty _)).2.2 0 2
    exact (by decide : ¬(univ.filter fun i => ¬G.Adj 0 i).card =
      (univ.filter fun i => ¬G.Adj 2 i).card) h)
  norm_num at strict ⊢; exact strict

-- Concentrating mass two at each end of the pendant edge attains the homogeneous bound
-- even though the same graph's uniform vertex masses give strict inequality (26 < 36).
example : let x : Fin 6 → ℝ := Pi.single 4 2 + Pi.single 5 2
    (∑ i, ∑ j ∈ mixed.neighborFinset i,
      ((mixed.edgeCliqueOrder s(i, j) : ℝ) / (mixed.edgeCliqueOrder s(i, j) - 1 : ℝ)) * x i * x j) =
      (∑ i, x i) ^ 2 := by
  let w (i j : Fin 6) : ℝ := if mixed.Adj i j then
    (mixed.edgeCliqueOrder s(i, j) : ℝ) / (mixed.edgeCliqueOrder s(i, j) - 1 : ℝ) else 0
  let x : Fin 6 → ℝ := Pi.single 4 2 + Pi.single 5 2
  have eval (f : Fin 6 → ℝ) : (∑ i, f i * x i) = 2 * f 4 + 2 * f 5 := by
    simp [x, mul_add, sum_add_distrib, Pi.single_apply, mul_ite]; ring
  have h (i : Fin 6) : (∑ j ∈ mixed.neighborFinset i,
      ((mixed.edgeCliqueOrder s(i, j) : ℝ) / (mixed.edgeCliqueOrder s(i, j) - 1 : ℝ)) * x i * x j) =
      (2 * w i 4 + 2 * w i 5) * x i := by
    rw [← eval]; simp only [neighborFinset_eq_filter, sum_filter, sum_mul]; apply sum_congr rfl
    intro j _; by_cases adj : mixed.Adj i j <;>
      simp only [w, adj, ite_true, ite_false, zero_mul]; ring
  have two : mixed.edgeCliqueOrder s(4, 5) = 2 := by decide +kernel
  have adj : mixed.Adj 4 5 := by decide
  have mass : ∑ i, x i = 4 := by
    simpa only [one_mul, mul_one, show (2 : ℝ) + 2 = 4 by norm_num] using eval (fun _ => 1)
  change (∑ i, ∑ j ∈ mixed.neighborFinset i, _ * x i * x j) = (∑ i, x i) ^ 2
  simp only [h, eval, mass]; norm_num [w, adj, adj.symm, show s(5, 4) = s((4 : Fin 6), 5) from
    Sym2.eq_swap, two]

-- Ordinary Turán maximality allows parts of sizes 3 and 2. Local equality requires equal sizes.
example : (turanGraph 5 2).IsTuranMaximal 2 ∧
    (∑ e ∈ (turanGraph 5 2).edgeFinset, ((turanGraph 5 2).edgeCliqueOrder e : ℝ) /
      ((turanGraph 5 2).edgeCliqueOrder e - 1 : ℝ)) < 25 / 2 := by
  let G := turanGraph 5 2
  refine ⟨isTuranMaximal_turanGraph (by decide), ?_⟩
  have strict := lt_of_le_of_ne G.localized_turan (fun eq ↦ by
    have sizes := ((G.localized_turan_eq_iff.mp eq).resolve_left (not_isEmpty_of_nonempty _)).2.2 0 1
    exact (by decide +kernel : ¬(univ.filter fun i ↦ ¬G.Adj 0 i).card =
      (univ.filter fun i ↦ ¬G.Adj 1 i).card) sizes)
  norm_num at strict ⊢; exact strict

-- The zero-vertex graph attains equality. With a vertex but no edge it is strict,
-- even though a repeated-vertex argument to the total clique-order function can be nonzero.
example (G : SimpleGraph (Fin 0)) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, (G.edgeCliqueOrder e : ℝ) / (G.edgeCliqueOrder e - 1 : ℝ)) = 0 := by
  simpa using G.localized_turan_eq_iff.mpr (Or.inl inferInstance)

example : (⊥ : SimpleGraph (Fin 2)).edgeCliqueOrder s(0, 1) = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).edgeCliqueOrder s(0, 0) = 1 := by decide +kernel
