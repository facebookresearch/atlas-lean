/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.BinPackingApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `p_eq_np_of_bin_packing_approximation_lt_three_halves`

Positive tests apply the main theorem at the concrete ratio $\rho = 5/4 < 3/2$ and check a
nonzero two-bin packing witness. A threshold test verifies that at $\rho = 3/2$, a three-bin
packing of a two-bin feasible instance satisfies both the packing invariants and the
multiplicative $(3/2)$-approximation bound for every feasible bin count $K$, so at $\rho = 3/2$
the returned bin count no longer separates two-bin-feasible instances.
-/

set_option autoImplicit false

namespace Cslib.BinPackingApproximationWanted.Test

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.BinPacking

/-- Positive test: applying `p_eq_np_of_bin_packing_approximation_lt_three_halves` at
$\rho = 5/4 < 3/2$. -/
example
    (pack : List ℕ × ℕ → List (List ℕ)) (hpoly : IsPolyTime pack)
    (hpacking : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      let bins := pack (items, capacity)
      bins.flatten.Perm items ∧ ∀ bin ∈ bins, bin.sum ≤ capacity)
    (happrox : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      ∀ K : ℕ, BinPackingFeasible (items, capacity, K) →
        ((pack (items, capacity)).length : ℝ) ≤ (5 / 4 : ℝ) * (K : ℝ)) :
    P = NP :=
  p_eq_np_of_bin_packing_approximation_lt_three_halves (5 / 4) (by norm_num) pack hpoly
    hpacking happrox

/-- Positive nonzero feasibility witness: the positive-item instance `([11, 11, 4, 6, 10], 21)`
(arising from the partitionable list `[2, 3, 5]`) fits into $2$ bins of capacity $21$. -/
example : BinPackingFeasible ([11, 11, 4, 6, 10], 21, 2) := by
  refine ⟨[[11, 10], [11, 4, 6]], rfl, ?_, ?_⟩
  · decide
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide

/-- Threshold boundary test at $\rho = 3/2$: for the nonzero two-bin feasible instance
`([11, 11, 4, 6, 10], 21)`, the three-bin packing `[[11, 10], [11, 4], [6]]` satisfies all
positivity, capacity, permutation, and $(3/2)$-approximation hypotheses for every feasible $K$,
yet uses $3 > 2$ bins, so at $\rho = 3/2$ the bin count no longer separates two-bin-feasible
instances, which is why the proof needs $\rho < 3/2$. -/
example :
    let items : List ℕ := [11, 11, 4, 6, 10]
    let capacity : ℕ := 21
    let bins : List (List ℕ) := [[11, 10], [11, 4], [6]]
    0 < capacity ∧
    (∀ size ∈ items, 0 < size ∧ size ≤ capacity) ∧
    bins.flatten.Perm items ∧
    (∀ bin ∈ bins, bin.sum ≤ capacity) ∧
    (∀ K : ℕ, BinPackingFeasible (items, capacity, K) →
      (bins.length : ℝ) ≤ (3 / 2 : ℝ) * (K : ℝ)) ∧
    ¬ (bins.length ≤ 2) := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, by decide⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  · intro K ⟨bs, hlen, hperm, hcap⟩
    dsimp only at hlen hperm hcap
    have hsum_le : ∀ (ls : List (List ℕ)), (∀ b ∈ ls, b.sum ≤ 21) →
        ls.flatten.sum ≤ 21 * ls.length := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons b ls ih =>
        intro h
        simp only [List.flatten_cons, List.sum_append, List.length_cons]
        have hb : b.sum ≤ 21 := h b (by simp)
        have hls : ls.flatten.sum ≤ 21 * ls.length := ih (fun c hc => h c (by simp [hc]))
        omega
    have htot : bs.flatten.sum = 42 := by
      rw [hperm.sum_eq]
      rfl
    have hle := hsum_le bs hcap
    have hK2 : (2 : ℕ) ≤ K := by omega
    have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    norm_num
    linarith

end Cslib.BinPackingApproximationWanted.Test
