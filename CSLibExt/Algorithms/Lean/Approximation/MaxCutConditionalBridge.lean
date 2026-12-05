/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditional
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation

/-!
# Weighted MAX-CUT: the graph model and the weight-matrix model

`MathlibExt.Combinatorics.Optimization.GoemansWilliamson.cutWeight` weighs the cut of a vertex
set `S` of a linearly ordered finite type by a weight `w i j` on the pairs `i < j`, as in
Goemans and Williamson. `cutWeight` of `MaxCutConditional` weighs the edges of a simple graph
that an assignment cuts. They agree when the weight of a pair is the weight of its edge, and zero
for a non-edge, and `S` is the set of vertices on the `true` side (`cutWeight_eq_gw`), so results
proved for either model transfer to the other.

## References

* M. X. Goemans and D. P. Williamson, Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming, J. ACM 42(6) (1995), 1115–1145, §2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxCut

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The weight matrix of a weighted graph: the weight of the edge `s(i, j)` when `i` and `j` are
adjacent, and zero otherwise. -/
def weightMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (w : Sym2 ι → ℝ) (i j : ι) : ℝ :=
  if G.Adj i j then w s(i, j) else 0

/-- The graph cut weight of an assignment is the weight-matrix cut weight of its `true` side. -/
theorem cutWeight_eq_gw (G : SimpleGraph ι) [DecidableRel G.Adj] (w : Sym2 ι → ℝ)
    (x : ι → Bool) :
    cutWeight G w x = MathlibExt.Combinatorics.Optimization.GoemansWilliamson.cutWeight
      (weightMatrix G w) (univ.filter fun i => x i = true) := by
  classical
  simp only [MathlibExt.Combinatorics.Optimization.GoemansWilliamson.cutWeight,
    MathlibExt.Combinatorics.Optimization.GoemansWilliamson.pairs, weightMatrix, cutWeight,
    mem_filter, mem_univ, true_and]
  have hrhs : ∀ p : ι × ι, (if (x p.1 = true ↔ x p.2 = true) then 0
      else if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) =
      if G.Adj p.1 p.2 then (if x p.1 ≠ x p.2 then w s(p.1, p.2) else 0) else 0 := by
    intro p
    cases h1 : x p.1 <;> cases h2 : x p.2 <;> by_cases ha : G.Adj p.1 p.2 <;> simp [ha]
  simp only [hrhs]
  conv_rhs => rw [← sum_filter, filter_filter]
  symm
  refine sum_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun e he => ?_) (fun p _ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp
    exact (SimpleGraph.mem_edgeFinset).2 hp.2
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp.1
      rw [h1, h2] at this
      exact lt_asymm this hq.1
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (SimpleGraph.mem_edgeFinset).1 he
      rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
      · exact ⟨(a, b), by simp [h, hab], rfl⟩
      · exact ⟨(b, a), by simp [h, hab.symm], Sym2.eq_swap⟩
  · simp

end Cslib.Algorithms.Lean.MaxCut
