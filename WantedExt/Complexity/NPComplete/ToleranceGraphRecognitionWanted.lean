/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOLERANCE GRAPH RECOGNITION is NP-complete

Source:
G. B. Mertzios, I. Sau and S. Zaks, "The recognition of tolerance and bounded tolerance graphs",
SIAM Journal on Computing 40 (2011), 1234-1257, doi:10.1137/090780328 (arXiv:1001.3251;
Section 1: the definition of tolerance graphs used below, and "both recognition problems are
NP-complete", membership in NP citing Hayward and Shamir);
R. B. Hayward and R. Shamir, "A note on tolerance graph recognition", Discrete Applied
Mathematics 143 (2004), 307-311 (membership in NP).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

/-!
# TOLERANCE GRAPH RECOGNITION is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` a tolerance graph?

Mertzios, Sau and Zaks (Section 1): "A simple undirected graph `G = (V, E)` on `n` vertices is a
tolerance graph if there exists a collection `I = {I_i | i = 1, 2, …, n}` of closed intervals on
the real line and a set `t = {t_i | i = 1, 2, …, n}` of positive numbers, such that for any two
vertices `v_i, v_j ∈ V`, `v_i v_j ∈ E` if and only if `|I_i ∩ I_j| ≥ min{t_i, t_j}`." Here
`|I|` is the length of an interval; they prove the recognition problem NP-complete.

The graph is given by an edge list on `Fin n`. Vertex `v` gets the closed interval
`[l v, r v]` with `l v ≤ r v` and the tolerance `t v > 0`, all real. The length of the
intersection of `[a, b]` and `[c, d]` is `max 0 (min b d - max a c)` (`overlap`), which is `0`
for disjoint intervals. The condition is required for distinct vertices (the graph has no
loops). Isolated vertices do not change the answer (an interval far from all others), so the
binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`toleranceGraphRecognition_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_toleranceGraphRecognition`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev ToleranceGraphRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : ToleranceGraphRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : ToleranceGraphRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- The length of the intersection of the intervals `[a, b]` and `[c, d]` (`0` if they are
disjoint). -/
noncomputable def overlap (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

/-- `(l, r, t)` is a tolerance representation of `G`: vertex `v` has the closed interval
`[l v, r v]` and the positive tolerance `t v`, and two distinct vertices are adjacent if and
only if their intervals intersect in length at least the smaller of their tolerances. -/
def IsToleranceRepresentation {V : Type*} (G : SimpleGraph V) (l r t : V → ℝ) : Prop :=
  (∀ v, l v ≤ r v ∧ 0 < t v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ min (t u) (t v) ≤ overlap (l u) (r u) (l v) (r v))

/-- The graph of the instance is a tolerance graph. -/
def ToleranceGraphRecognitionFeasible (i : ToleranceGraphRecognitionInstance) : Prop :=
  ∃ l r t : Fin i.1 → ℝ, IsToleranceRepresentation (Graph i) l r t

open Classical in
/-- TOLERANCE GRAPH RECOGNITION as a decision problem over bitstrings. -/
noncomputable def toleranceGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ToleranceGraphRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ ToleranceGraphRecognitionFeasible i)
  | none => false

/-- **TOLERANCE GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time.

For membership: Hayward and Shamir (2004), as Mertzios, Sau and Zaks (2011), Section 1, cite it. -/
public theorem_wanted toleranceGraphRecognition_mem_NP :
    toleranceGraphRecognitionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOLERANCE GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Mertzios, Sau and Zaks (2011). -/
public theorem_wanted satDec_polyManyOneRed_toleranceGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec toleranceGraphRecognitionDec

end MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
