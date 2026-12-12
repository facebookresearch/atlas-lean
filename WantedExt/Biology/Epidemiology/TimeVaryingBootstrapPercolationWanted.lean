/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Time-varying-threshold bootstrap percolation and classical thresholds

For a finite graph `G` and a **percolation function** `F : ℕ → ℕ`, `F(t)`-bootstrap percolation
started from a finite set `A₀` of infected vertices evolves by infecting, at each time `t`, every
vertex with at least `F t` already-infected neighbors:

  `A_{t+1} = A_t ∪ {v : |N(v) ∩ A_t| ≥ F(t)}`   (`step`, `infected`),

with final infected set `A_∞ = ⋃_t A_t` (`final`). Classical `m`-bootstrap percolation is the
constant case `F ≡ m`. A finite set is a **percolating set** if its final infected set is
everything (`IsPercolating`), and **minimal** if no proper subset percolates
(`IsMinimalPercolating`); Luo and Schaposnik model a pathogen whose transmissibility changes over
time by mutation this way, with `F(t) = ⌈1/β(t)⌉` for a time-dependent transmission probability
`β(t)`.

**Reduction to classical thresholds.** If `F` attains its minimum `m` infinitely often, `F(t)`-
bootstrap percolation has the same final infected set as classical `m`-bootstrap percolation,
for every starting set (`final_eq_of_min_infinitely_often`, the source's Proposition 4). Luo and
Schaposnik state the consequence that the two models then also share the same critical
initial-infection probability; that is a probabilistic corollary of the final sets agreeing
pointwise and is not stated separately here.

## Implementation notes

The source's Theorem 23, a greedy algorithm that finds a smallest minimal percolating set on a
finite rooted tree in polynomial time, is not covered here: it is an algorithm-correctness and
running-time claim rather than a single closed mathematical statement, and belongs on a page of
its own (`IsMinimalPercolating` and `IsPercolating` are provided so that page can state it without
redefining the model).

Source: Yuyuan Luo and Laura P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 2, Proposition 4 (Sections 3 and 6),
https://doi.org/10.48550/arXiv.1911.01988.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Epidemiology.TimeVaryingBootstrapPercolationWanted

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One step of `F(t)`-bootstrap percolation: every already-infected vertex of `A` stays infected,
and a susceptible vertex is infected once at least `F t` of its neighbors are in `A`. -/
def step (F : ℕ → ℕ) (t : ℕ) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun v => F t ≤ (G.neighborFinset v ∩ A).card)

/-- The sequence of infected sets of `F(t)`-bootstrap percolation started from `A₀`, with
`infected F A₀ 0 = A₀` and `infected F A₀ (t + 1)` obtained from `infected F A₀ t` by `step`. -/
def infected (F : ℕ → ℕ) (A₀ : Finset V) : ℕ → Finset V
  | 0 => A₀
  | t + 1 => step (G := G) F t (infected F A₀ t)

/-- The final infected set `A_∞` of `F(t)`-bootstrap percolation started from `A₀`: the union of
the infected sets at every time. -/
def final (F : ℕ → ℕ) (A₀ : Finset V) : Set V :=
  ⋃ t, (infected (G := G) F A₀ t : Set V)

/-- `A₀` is a **percolating set**: `F(t)`-bootstrap percolation started from `A₀` eventually
infects every vertex. -/
def IsPercolating (F : ℕ → ℕ) (A₀ : Finset V) : Prop :=
  final (G := G) F A₀ = Set.univ

/-- `A₀` is a **minimal percolating set**: it percolates, and no proper subset of it does. -/
def IsMinimalPercolating (F : ℕ → ℕ) (A₀ : Finset V) : Prop :=
  IsPercolating (G := G) F A₀ ∧ ∀ A : Finset V, A ⊂ A₀ → ¬ IsPercolating (G := G) F A

/-- **Reduction to classical thresholds** (Luo–Schaposnik 2019, Proposition 4). Let `G` be a
finite graph and `F : ℕ → ℕ` a percolation function that attains a value `m` (`hmin`: `m` is a
lower bound of `F`) infinitely often (`hinf`). Then, started from any finite set `A₀`, `F(t)`-
bootstrap percolation has the same final infected set as classical `m`-bootstrap percolation
(the constant percolation function `fun _ => m`). -/
theorem_wanted final_eq_of_min_infinitely_often (F : ℕ → ℕ) (m : ℕ) (hmin : ∀ t, m ≤ F t)
    (hinf : {t | F t = m}.Infinite) (A₀ : Finset V) :
    final (G := G) F A₀ = final (G := G) (fun _ => m) A₀

end WantedExt.Biology.Epidemiology.TimeVaryingBootstrapPercolationWanted
