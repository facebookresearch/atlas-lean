/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MoranPhaseTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Phase transition of the birth-death Moran process on undirected graphs

Each vertex of a connected finite simple graph `G` on `n` vertices holds a mutant, of fitness
`r > 0`, or a resident, of fitness `1`. In each step of the birth-death Moran process
(`BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`) an individual is chosen to
reproduce with probability proportional to its fitness, and its offspring replaces the individual
at a uniformly random neighbour. `f_{G,r}` (`BirthDeathMoran.fixationProb G (fun _ => r)
(fun _ => 1)`) is the probability that the mutants take over the graph from a single mutant placed
at a uniformly random vertex, and `MoranPhaseTransition.extinctionProbFrom G (fun _ => r)
(fun _ => 1) S` is the probability that the mutants started from the set `S` die out.

Goldberg, Lapinskas and Richerby prove that every large connected graph shows a sharp phase
transition at `r = 1`: for every `C > 0`, once `n` is large enough, `f_{G,r} < 1 / n^C` for
`r < 1` and `f_{G,r} > (log n)^C / n` for `r > 1`, while `f_{G,1} = 1 / n`.

## Main statements

* `fixationProb_phase_transition`: **Theorems 42, 43 and 2 of Goldberg, Lapinskas and
  Richerby**. For `0 < r' < 1` there are `C > 0` and `N` such that on every connected graph with
  `n ≥ N` vertices at most one initial mutant of fitness `r'` dies out with probability at least
  `1 - exp (-exp (C (log n)^{1/3}))`; for `r > 1` there are `C > 0` and `N` such that
  `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` on every connected graph with `n ≥ N` vertices; and for
  all `C, r > 0`, on every connected graph with enough vertices, `f_{G,r} < 1 / n^C` if `r < 1`,
  `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if `r > 1`.

The value `f_{G,1} = 1 / n` holds on every connected graph
(`MoranPhaseTransition.fixationProb_one`), parts 1 and 2 imply part 3
(`MoranPhaseTransition.fixationProb_trichotomy_of_bounds`), the three parts hold on the connected
regular graphs (`MoranPhaseTransition.fixationProb_phase_transition_of_isRegular`), and on a
connected graph the mutants fix or die out with probability `1`
(`MoranPhaseTransition.extinctionProbFrom_add_fixationProbFrom`).

## References

* L. A. Goldberg, J. Lapinskas and D. Richerby, *Phase transitions of the Moran process and
  algorithmic consequences*, Random Structures Algorithms 56 (2020) 597–647,
  <https://doi.org/10.1002/rsa.20890>; arXiv:1804.02293v4, Section 1.2, Theorem 2, and
  Section 4.3, Theorems 42 and 43.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.MoranPhaseTransitionWanted

open Finset
open Domains.Biology.Ecology.BirthDeathMoran (fixationProb)
open Domains.Biology.Ecology.MoranPhaseTransition (extinctionProbFrom)

universe u

/-- **Phase transition at `r = 1` of the birth-death Moran process on connected graphs.** For a
finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, let `f_{G,r}` be
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`: in the birth-death Moran process on
`G`, mutants have fitness `r` and residents fitness `1`, in each step an individual is chosen to
reproduce with probability proportional to its fitness and its offspring replaces the individual
at a uniformly random neighbour, and `f_{G,r}` is the average over the vertices `v` of the
probability that the mutants started from `{v}` take over `V`. For a set `S` of initial mutants,
`MoranPhaseTransition.extinctionProbFrom G (fun _ => r) (fun _ => 1) S` is the limit as `m → ∞`
of the probability that no mutant is left after `m` steps. Logarithms are natural. Then:

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, for every connected `G` with
   `n ≥ N` and every mutant set `S` with `|S| ≤ 1`, the mutants of fitness `r'` started from `S`
   die out with probability at least `1 - exp (-exp (C (log n)^{1/3}))`;
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` for every connected `G` with `n ≥ N`;
3. for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that every connected `G` with `n ≥ N` has
   `f_{G,r} < 1 / n^C` if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n`
   if `r > 1`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Theorem 42 (part 1), Theorem 43 (part 2) and Theorem 2 (part 3). -/
public theorem_wanted fixationProb_phase_transition :
    (∀ r' : ℝ, 0 < r' → r' < 1 → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
      ∀ S : Finset V, #S ≤ 1 →
        1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
          extinctionProbFrom G (fun _ => r') (fun _ => 1) S) ∧
    (∀ r : ℝ, 1 < r → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
          fixationProb G (fun _ => r) (fun _ => 1)) ∧
    ∀ C : ℝ, 0 < C → ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        (r < 1 → fixationProb G (fun _ => r) (fun _ => 1) < 1 / (Fintype.card V : ℝ) ^ C) ∧
        (r = 1 → fixationProb G (fun _ => r) (fun _ => 1) = 1 / Fintype.card V) ∧
        (1 < r → Real.log (Fintype.card V) ^ C / Fintype.card V <
          fixationProb G (fun _ => r) (fun _ => 1))

end WantedExt.Biology.Ecology.MoranPhaseTransitionWanted
