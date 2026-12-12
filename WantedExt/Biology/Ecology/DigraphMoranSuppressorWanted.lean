/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Strongly connected digraphs without a fixation phase transition

Goldberg, Lapinskas and Richerby study the Moran process on a strongly
connected digraph `G`: a vertex reproduces with probability proportional to
its fitness and its offspring replaces the individual at a uniformly random
out-neighbour, mutants have fitness `r` and residents fitness `1`, and
`fixationProb` is the probability that the mutants take over when the single
initial mutant is placed at a uniformly random vertex.

On undirected graphs the fixation probability has a phase transition at
`r = 1`. The source shows that on digraphs it need not: there is a family of
strongly connected digraphs on which the fixation probability is `Θ(1/n)` for
every fixed `r`, advantageous or not. `suppressor k a` is the family: on
`w₁, …, w_{ka}, v₁, …, v_k` it has the directed cycle
`w₁ → ⋯ → w_{ka} → v_k → ⋯ → v₁ → w₁` together with an arc from each `w` of
the `i`-th block of `a` consecutive `w`s to `vᵢ`, so it has `k(a + 1)`
vertices. Vertices are `Fin (k * a) ⊕ Fin k`, the `i`-th block is
`{j // j / a = i}`, and the cycle and block arcs are as the page writes them.

The process is defined here for digraphs in the style of the repository's
undirected `BirthDeathMoran`: `dispersal` spreads an offspring uniformly over
the out-neighbours, a vertex with no out-neighbour keeping its own offspring;
`transitionMatrix` is the step on mutant sets; `fixationProbFrom` is the limit
of the entry at the all-mutant state, and `fixationProb` averages it over the
single-mutant starts.

Sources: Leslie Ann Goldberg, John Lapinskas and David Richerby, "Phase
transitions of the Moran process and algorithmic consequences", Random
Structures & Algorithms 56 (2020), 597-647,
https://doi.org/10.1002/rsa.20890; read in arXiv:1804.02293, whose numbering
the page uses: Theorem 3 of Section 1 and Theorems 60 and 61 of Section 7,
https://doi.org/10.48550/arXiv.1804.02293.
-/

namespace WantedExt.Biology.Ecology.DigraphMoranSuppressorWanted

open Finset Filter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight with which the offspring of the individual at `u` is placed at
`v`: the uniform weight over the out-neighbours of `u`, and `1` at `u` itself
when `u` has no out-neighbour. -/
noncomputable def dispersal (G : Digraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  if #{w | G.Adj u w} = 0 then (if u = v then 1 else 0)
  else if G.Adj u v then ((#{w | G.Adj u w} : ℝ))⁻¹ else 0

/-- The fitness at `u` in the state `S`: `r` for a mutant, `1` for a
resident. -/
def fitness (r : ℝ) (S : Finset V) (u : V) : ℝ := if u ∈ S then r else 1

/-- The state after the individual at `u` places its offspring at `v`. -/
def replace (S : Finset V) (u v : V) : Finset V :=
  if u ∈ S then insert v S else S.erase v

/-- The transition matrix of the Moran process on the digraph `G` with mutant
fitness `r`: a step picks `u` with weight proportional to its fitness and `v`
with weight `dispersal G u v`, and the state becomes `replace S u v`. -/
noncomputable def transitionMatrix (G : Digraph V) [DecidableRel G.Adj] (r : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => ∑ u, ∑ v,
    fitness r S u / (∑ w, fitness r S w) * dispersal G u v *
      if replace S u v = T then 1 else 0

/-- The fixation probability from the mutant set `S`: the limit of the entry
of the `n`-th power of the transition matrix at the all-mutant state. -/
noncomputable def fixationProbFrom (G : Digraph V) [DecidableRel G.Adj] (r : ℝ)
    (S : Finset V) : ℝ :=
  limUnder atTop fun n => (transitionMatrix G r ^ n) S univ

/-- The fixation probability of a single mutant of fitness `r` placed at a
uniformly random vertex. -/
noncomputable def fixationProb (G : Digraph V) [DecidableRel G.Adj] (r : ℝ) : ℝ :=
  (∑ v, fixationProbFrom G r {v}) / Fintype.card V

/-- The source's digraph `G_{k,a}` on `w₁, …, w_{ka}, v₁, …, v_k`: the
directed cycle `w₁ → ⋯ → w_{ka} → v_k → ⋯ → v₁ → w₁`, and an arc from each
`w` of the `i`-th block of `a` consecutive `w`s to `vᵢ`. -/
def suppressor (k a : ℕ) : Digraph (Fin (k * a) ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => (j : ℕ) = (i : ℕ) + 1
    | .inl i, .inr m => (m : ℕ) = (i : ℕ) / a
    | .inr m, .inl j => (m : ℕ) = 0 ∧ (j : ℕ) = 0
    | .inr m, .inr m' => (m : ℕ) = (m' : ℕ) + 1

instance (k a : ℕ) : DecidableRel (suppressor k a).Adj := by
  intro u v
  cases u <;> cases v <;> simp [suppressor] <;> infer_instance

/-- **The suppressor family is strongly connected** (Goldberg, Lapinskas and
Richerby, Section 7). Every vertex of `G_{k,a}` reaches every other along the
arcs, for `k, a ≥ 1`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Section 7 (arXiv:1804.02293). -/
theorem_wanted suppressor_stronglyConnected (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (u v : Fin (k * a) ⊕ Fin k) :
    Relation.ReflTransGen (suppressor k a).Adj u v

/-- **An advantageous mutant does not sweep** (Goldberg, Lapinskas and
Richerby, Theorem 60). For `r > 1`, with blocks of `a = ⌈4r⌉` vertices and at
least two blocks, a mutant of fitness `r` fixates with probability at most
`72 r log₂(r + 1) / n`, where `n = k(a + 1)` is the number of vertices.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorem 60 (Section 7 of arXiv:1804.02293). -/
theorem_wanted fixationProb_suppressor_le (r : ℝ) (hr : 1 < r) (k : ℕ)
    (hk : 2 ≤ k) :
    fixationProb (suppressor k ⌈4 * r⌉₊) r ≤
      72 * r * Real.logb 2 (r + 1) / (k * (⌈4 * r⌉₊ + 1))

/-- **A disadvantageous mutant is not swept away** (Goldberg, Lapinskas and
Richerby, Theorem 61). For `r > 1`, with blocks of `a = ⌈4r⌉` vertices and
`k ≥ 7 + ⌈log₂(5r²)⌉` blocks, a mutant of fitness `1/r` fixates with
probability at least `1 / (n (9r)^(60 r²))`, where `n = k(a + 1)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorem 61 (Section 7 of arXiv:1804.02293). -/
theorem_wanted le_fixationProb_suppressor (r : ℝ) (hr : 1 < r) (k : ℕ)
    (hk : 7 + ⌈Real.logb 2 (5 * r ^ 2)⌉₊ ≤ k) :
    1 / ((k * (⌈4 * r⌉₊ + 1) : ℝ) * (9 * r) ^ (60 * r ^ 2)) ≤
      fixationProb (suppressor k ⌈4 * r⌉₊) (1 / r)

/-- **No fixation phase transition** (Goldberg, Lapinskas and Richerby,
Theorem 3). There is a family of strongly connected digraphs and a positive
function `C` such that for every fitness `r > 0` the fixation probability on
every large enough member is between `1 / (C r · n)` and `C r / n`: the
family suppresses selection so completely that advantageous and
disadvantageous mutants fixate with the same order of probability.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorem 3 (Section 1 of arXiv:1804.02293). -/
theorem_wanted exists_no_phase_transition :
    ∃ (a : ℝ → ℕ) (C : ℝ → ℝ), (∀ r > 0, 0 < C r) ∧
      ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K,
        1 / (C r * (k * (a r + 1) : ℝ)) ≤ fixationProb (suppressor k (a r)) r ∧
          fixationProb (suppressor k (a r)) r ≤ C r / (k * (a r + 1) : ℝ)

end WantedExt.Biology.Ecology.DigraphMoranSuppressorWanted
