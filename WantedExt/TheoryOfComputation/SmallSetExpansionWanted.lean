/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.PseudorandomGrassmannWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cslib.SmallSetExpansionWanted

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

/-!
# The small-set expansion hypothesis

The Raghavendra-Steurer small-set expansion hypothesis: for every `η > 0` there is a `δ > 0`
such that distinguishing `d`-regular graphs with a `δ`-measure set of edge expansion at most
`η` from those where every `δ`-measure set has expansion at least `1 - η` is NP-hard.
-/

/-- **Small-set expansion instances.** A vertex count `n` and a list of edges on the vertices
`0, …, n - 1`, decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. -/
abbrev SSEInstance := ℕ × List (ℕ × ℕ)

/-- **Graph of a small-set expansion instance.** The simple graph on `Fin n` whose edges are the
listed pairs, read in either orientation; loops are dropped and pairs with an endpoint at
least `n` contribute no edge. -/
abbrev sseGraph (i : SSEInstance) : SimpleGraph (Fin i.1) :=
  SimpleGraph.fromRel fun a b => ((a : ℕ), (b : ℕ)) ∈ i.2

/-- **YES instances of small-set expansion.** A `d`-regular instance with `d ≥ 1` on a nonempty
vertex set that has a vertex set `S` of measure `|S| / |V| = δ` whose edge expansion `Φ(S)`
is at most `η`, where `Φ` is
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSEYesInst (η δ : ℝ) (i : SSEInstance) : Prop :=
  0 < i.1 ∧ ∃ d, 1 ≤ d ∧ (sseGraph i).IsRegularOfDegree d ∧
    ∃ S : Finset (Fin i.1), ∃ h : S.Nonempty,
      (S.card : ℝ) / (Fintype.card (Fin i.1) : ℝ) = δ ∧ Φ (sseGraph i) S h ≤ η

/-- **NO instances of small-set expansion.** A `d`-regular instance with `d ≥ 1` on a nonempty
vertex set in which every vertex set `S` of measure `|S| / |V| = δ` has edge expansion `Φ(S)`
at least `1 - η`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSENoInst (η δ : ℝ) (i : SSEInstance) : Prop :=
  0 < i.1 ∧ ∃ d, 1 ≤ d ∧ (sseGraph i).IsRegularOfDegree d ∧
    ∀ S : Finset (Fin i.1), ∀ h : S.Nonempty,
      (S.card : ℝ) / (Fintype.card (Fin i.1) : ℝ) = δ → 1 - η ≤ Φ (sseGraph i) S h

/-- **YES bitstrings of small-set expansion.** A bitstring is a YES bitstring for `SSE(η, δ)`
when it decodes to a YES instance: a `d`-regular graph with `d ≥ 1` on a nonempty vertex set
having a set of measure `δ` with expansion at most `η`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSEYes (η δ : ℝ) : Set (List Bool) :=
  { x | ∃ i : SSEInstance, bitDecode (α := SSEInstance) x = some i ∧ SSEYesInst η δ i }

/-- **NO bitstrings of small-set expansion.** A bitstring is a NO bitstring for `SSE(η, δ)`
when it decodes to a NO instance: a `d`-regular graph with `d ≥ 1` on a nonempty vertex set
in which every set of measure `δ` has expansion at least `1 - η`.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
noncomputable def SSENo (η δ : ℝ) : Set (List Bool) :=
  { x | ∃ i : SSEInstance, bitDecode (α := SSEInstance) x = some i ∧ SSENoInst η δ i }

/-- **The small-set expansion hypothesis (Raghavendra-Steurer).** For every real `η > 0` there
is a real `δ > 0` such that the small-set expansion problem `SSE(η, δ)` is NP-hard: every
decision problem in NP has a polynomial-time reduction mapping its yes-instances to YES
graphs and its no-instances to NO graphs. A YES graph is a `d`-regular graph with `d ≥ 1` on
a nonempty finite vertex set having a vertex set `S` of measure `|S| / |V| = δ` with edge
expansion `Φ(S) ≤ η`; a NO graph is such a regular graph in which every vertex set of
measure `δ` has `Φ(S) ≥ 1 - η`, where `Φ` is the edge expansion
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`. Graphs are
encoded as a vertex count with an edge list, via the canonical bitstring encoding; bitstrings
that do not decode, and instances that are empty or not regular of positive degree, are
outside the promise. Finiteness, nonemptiness and positive degree are standard source-backed
hypotheses the terse page omits: without them the measure and the expansion quotient are
not defined.

Source: P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture",
STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion
problems", CCC (2012). -/
public theorem_wanted small_set_expansion_hypothesis :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : DecisionProblem, A ∈ NP →
        ∃ f : List Bool → List Bool, IsPolyTime f ∧
          (∀ x, A x = true → f x ∈ SSEYes η δ) ∧
          (∀ x, A x = false → f x ∈ SSENo η δ)

end Cslib.SmallSetExpansionWanted
