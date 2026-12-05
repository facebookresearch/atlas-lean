/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.PseudorandomGrassmannWanted
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cslib.SmallSetExpansionWanted

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
open Cslib.Complexity.Karp (edgeGraph)

/-!
# The small-set expansion hypothesis

The Raghavendra-Steurer small-set expansion hypothesis: for every `η` with `0 < η < 1/2` there
is a `δ > 0` such that distinguishing `d`-regular graphs with a `δ`-measure set of edge
expansion at most `η` from those where every `δ`-measure set has expansion at least `1 - η` is
NP-hard. On that range the two cases are disjoint, since `η < 1 - η`.

An instance is a vertex count `n` with a list of pairs of natural numbers, and its graph is
`Cslib.Complexity.Karp.edgeGraph n E`: the pairs read in either orientation, loops dropped, and
pairs with an endpoint at least `n` contributing no edge.
-/

open Classical in
/-- **YES instances of small-set expansion.** An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a YES instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` (the pairs read in either orientation as the edges of a simple
graph on `{0, …, n - 1}`, with loops and pairs having an endpoint at least `n` discarded) is
`d`-regular for some `d ≥ 1`, and some nonempty vertex subset `S` of measure `|S| / n = δ` has edge
expansion `Φ(S)` at most `η`, where `Φ` is
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`. Here `η` and `δ` are
any reals, so at `δ = 0` no instance is a YES instance. Raghavendra and Steurer (Problem 1) and
Raghavendra, Steurer and Tulsiani (Problem 5.3) state this case for a regular graph and positive
constants `η` and `δ`, with a set of measure exactly `δ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSEYesInst (η δ : ℝ) (i : ℕ × List (ℕ × ℕ)) : Prop :=
  0 < i.1 ∧ ∃ d, 1 ≤ d ∧ (edgeGraph i.1 i.2).IsRegularOfDegree d ∧
    ∃ S : Finset (Fin i.1), ∃ h : S.Nonempty,
      (S.card : ℝ) / (Fintype.card (Fin i.1) : ℝ) = δ ∧ Φ (edgeGraph i.1 i.2) S h ≤ η

open Classical in
/-- **NO instances of small-set expansion.** An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a NO instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` (the pairs read in either orientation as the edges of a simple
graph on `{0, …, n - 1}`, with loops and pairs having an endpoint at least `n` discarded) is
`d`-regular for some `d ≥ 1`, and every nonempty vertex subset `S` of measure `|S| / n = δ` has edge
expansion `Φ(S)` at least `1 - η`. Here `η` and `δ` are any reals; when no nonempty subset has
measure `δ` (for instance when `δ = 0`), the last condition holds vacuously. Raghavendra and Steurer
(Problem 1) and Raghavendra, Steurer and Tulsiani (Problem 5.3) state this case for a regular graph
and positive constants `η` and `δ`, with sets of measure exactly `δ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSENoInst (η δ : ℝ) (i : ℕ × List (ℕ × ℕ)) : Prop :=
  0 < i.1 ∧ ∃ d, 1 ≤ d ∧ (edgeGraph i.1 i.2).IsRegularOfDegree d ∧
    ∀ S : Finset (Fin i.1), ∀ h : S.Nonempty,
      (S.card : ℝ) / (Fintype.card (Fin i.1) : ℝ) = δ → 1 - η ≤ Φ (edgeGraph i.1 i.2) S h

/-- **YES bitstrings of small-set expansion.** A bitstring is a YES bitstring for `SSE(η, δ)` when
it decodes, with the canonical bitstring encoding of a natural number paired with a list of pairs of
natural numbers, to a YES instance: a vertex count and a pair list whose graph (the pairs read in
either orientation as the edges of a simple graph on `{0, …, n - 1}`, with loops and pairs having an
endpoint at least `n` discarded) is `d`-regular with `d ≥ 1` on a nonempty vertex set and has a
nonempty vertex subset of measure `δ` with expansion at most `η`, for any reals `η` and `δ`. A
bitstring that does not decode is not a YES bitstring. The sources' YES case (Raghavendra and
Steurer, Problem 1; Raghavendra, Steurer and Tulsiani, Problem 5.3) is about a regular graph and
positive constants `η` and `δ`, with a set of measure exactly `δ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSEYes (η δ : ℝ) : Set (List Bool) :=
  { x | ∃ i : ℕ × List (ℕ × ℕ), bitDecode (α := ℕ × List (ℕ × ℕ)) x = some i ∧
    SSEYesInst η δ i }

/-- **NO bitstrings of small-set expansion.** A bitstring is a NO bitstring for `SSE(η, δ)` when it
decodes, with the canonical bitstring encoding of a natural number paired with a list of pairs of
natural numbers, to a NO instance: a vertex count and a pair list whose graph (the pairs read in
either orientation as the edges of a simple graph on `{0, …, n - 1}`, with loops and pairs having an
endpoint at least `n` discarded) is `d`-regular with `d ≥ 1` on a nonempty vertex set and in which
every nonempty vertex subset of measure `δ` has expansion at least `1 - η`, for any reals `η` and
`δ`. A bitstring that does not decode is not a NO bitstring. The sources' NO case (Raghavendra and
Steurer, Problem 1; Raghavendra, Steurer and Tulsiani, Problem 5.3) is about a regular graph and
positive constants `η` and `δ`, with sets of measure exactly `δ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSENo (η δ : ℝ) : Set (List Bool) :=
  { x | ∃ i : ℕ × List (ℕ × ℕ), bitDecode (α := ℕ × List (ℕ × ℕ)) x = some i ∧
    SSENoInst η δ i }

/-- **The small-set expansion hypothesis (Raghavendra-Steurer).** For every real `η` with
`0 < η < 1/2` there is a real `δ > 0` such that the small-set expansion problem `SSE(η, δ)` is
NP-hard: every decision problem in NP has a polynomial-time reduction mapping its
yes-instances to YES graphs and its no-instances to NO graphs. A YES graph is a `d`-regular
graph with `d ≥ 1` on a nonempty finite vertex set having a nonempty vertex subset `S` of
measure `|S| / |V| = δ` with edge expansion `Φ(S) ≤ η`; a NO graph is such a regular graph in
which every nonempty vertex subset of measure `δ` has `Φ(S) ≥ 1 - η`, where `Φ` is the edge
expansion
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`. Graphs are
encoded as a vertex count with an edge list, via the canonical bitstring encoding; bitstrings
that do not decode, and instances that are empty or not regular of positive degree, are
outside the promise. The bound `η < 1/2` makes `η < 1 - η`, so no graph is both a YES and a NO graph
for the same `δ` and a reduction must distinguish the two cases; for `η ≥ 1/2` the two cases
can overlap. The statement for every `η > 0` follows: increasing the tolerance keeps both
membership implications, so the reduction for `min η (1/4)` serves `η` with the same `δ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
public theorem_wanted small_set_expansion_hypothesis :
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : DecisionProblem, A ∈ NP →
        ∃ f : List Bool → List Bool, IsPolyTime f ∧
          (∀ x, A x = true → f x ∈ SSEYes η δ) ∧
          (∀ x, A x = false → f x ∈ SSENo η δ)

end Cslib.SmallSetExpansionWanted
