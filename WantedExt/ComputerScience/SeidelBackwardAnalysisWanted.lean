/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import MathlibExt.Geometry.LinearProgramming
public import Mathlib.Data.Fin.Embedding

@[expose] public section

open scoped BigOperators
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry (LinearProgram)

namespace Cslib.Algorithms.Lean.Geometry

open Classical in
/-- **The optimum changes with probability at most `d / i`.** Let `lp` give an objective
vector and `d + n` indexed closed halfspaces in `ℝ^d`. The nonzero row normals specify
proper halfspaces. For every constraint subset containing the first `d` rows, assume that
the objective is bounded above and, when feasible, has a unique optimal point lying on
exactly `d` of that subset's bounding hyperplanes, counted by constraint index.

Keep the first `d` rows fixed and insert the remaining `n` rows in uniformly random order.
For `1 ≤ i ≤ n`, the unconditional probability that the system after insertion `i` is
feasible and its optimum differs from the previous optimum is at most `d / i`.
Infeasible prefixes contribute zero. Some tight constraints can belong to the fixed seed,
so the conclusion is an upper bound. Coordinates have no sign restriction.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 7, “Backwards Analysis for Randomized LP”:
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted prob_optimum_changes_le {d n i : ℕ} (lp : LinearProgram d (d + n))
    (hnormal : ∀ j, lp.A j ≠ 0) (hi : 1 ≤ i) (hin : i ≤ n) :
    let seed := (Finset.univ : Finset (Fin (d + n))).filter (fun j => j.val < d)
    let P (s : Finset (Fin (d + n))) : Set (Fin d → ℝ) :=
      {x | ∀ j ∈ s, lp.A j ⬝ᵥ x ≤ lp.b j}
    let Opt (s : Finset (Fin (d + n))) (x : Fin d → ℝ) :=
      x ∈ P s ∧ IsMaxOn lp.objective (P s) x
    let rows (order : List (Fin n)) (k : ℕ) :=
      seed ∪ (order.take k).toFinset.map (Fin.natAddEmb d)
    ∀ (hbounded : ∀ s, seed ⊆ s → BddAbove (lp.objective '' P s))
      (hunique : ∀ s, seed ⊆ s → (P s).Nonempty → ∃! x, Opt s x)
      (htight : ∀ s, seed ⊆ s → ∀ x, Opt s x →
        (s.filter (fun j => lp.A j ⬝ᵥ x = lp.b j)).card = d),
      ((uniformPermutation (List.finRange n)).toOuterMeasure
        {order | ∃ x y, Opt (rows order (i - 1)) x ∧ Opt (rows order i) y ∧ x ≠ y}).toReal ≤
          (d : ℝ) / i

end Cslib.Algorithms.Lean.Geometry
