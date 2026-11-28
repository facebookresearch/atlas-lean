/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EMBEDDING DIMENSION is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982),
89-99, doi:10.1016/0196-6774(82)90011-6, problem [4] EMBEDDING DIMENSION (reference: Dewdney;
transformation from VERTEX COVER);
A. K. Dewdney, "The embedding dimension of a graph", Report No. 52, Department of Computer
Science, University of Western Ontario, London, Ontario (1979), as cited by the column
(Dewdney's report was not available; the column records the result and its attribution).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import WantedExt.Complexity.NPComplete.NesetrilRodlDimensionWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension

open NesetrilRodlDimension (NesetrilRodlDimensionInstance Graph)

/-!
# EMBEDDING DIMENSION is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K`.
QUESTION: does `G` have embedding dimension `K` or less, i.e., is there a one-to-one function
`f : V → {0, 1, 2}^K` such that, for all `u, v ∈ V`, `{u, v} ∈ E` if and only if `f(u)` and
`f(v)` differ by at most `1` in every component?

The column reads the question as asking whether `G` is an induced subgraph of the graph on
`{0, 1, 2}^K` that joins two distinct tuples whose component-wise differences are all at most
`1` (`Host K` below). The question is therefore the existence of a Mathlib graph embedding
`Graph i ↪g Host K` (`SimpleGraph.Embedding`: an injective map with `Host K` adjacency of the
images equivalent to adjacency in `G`). The equivalence is read for distinct `u` and `v`, where
both sides are false for `u = v`: the clause read literally for `u = v` too would make every graph
with a vertex a no-instance, since `f(u)` agrees with itself while `{u, u}` is not an edge.

The instance has the shape of NESETRIL-RODL DIMENSION
(`WantedExt.Complexity.NPComplete.NesetrilRodlDimensionWanted`), whose instance type and
`Graph` are reused (the column calls the similarity of the two problems only superficial): the
number of vertices `n = |V|` in unary, as the length of a list `[true, ..., true]`, a simple edge
list on `Fin n`, and `K`. A graph is given with its vertex set; a binary `n` would make the
problem succinct, since isolated vertices would cost no input while `f` must give each of them a
tuple. A `K`-tuple over `{0, 1, 2}` is a function `Fin K → Fin 3`.

Membership in NP: for `K ≥ |V|` the answer is yes, since the column notes that a graph with `n`
vertices has embedding dimension at most `n` (put `f(u)_w = 0` if `u = w`, `1` if `u` and `w`
are adjacent, `2` otherwise, and `0` in any further component); for `K < |V|` the certificate
`f` has `|V| · K < |V|²` components.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: `n` is written in unary as `[true, ..., true]`, the edge
list describes a simple graph on `0, ..., n - 1`, and `K` is positive. -/
def WellFormed (i : NesetrilRodlDimensionInstance) : Prop :=
  (∀ b ∈ i.1, b = true) ∧
    (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

/-- The graph on `{0, 1, 2}^K` (functions `Fin K → Fin 3`) joining two distinct tuples whose
components differ by at most `1` everywhere. -/
def Host (K : ℕ) : SimpleGraph (Fin K → Fin 3) :=
  SimpleGraph.fromRel fun f g => ∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1

/-- `G` embeds into `Host K` as an induced subgraph: some one-to-one `f : V → {0, 1, 2}^K` has
`{u, v} ∈ E` iff `f(u)` and `f(v)` are adjacent in `Host K`. -/
def EmbeddingDimensionFeasible (i : NesetrilRodlDimensionInstance) : Prop :=
  Nonempty (Graph i ↪g Host i.2.2)

open Classical in
/-- EMBEDDING DIMENSION as a decision problem over bitstrings. -/
noncomputable def embeddingDimensionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NesetrilRodlDimensionInstance) x with
  | some i => decide (WellFormed i ∧ EmbeddingDimensionFeasible i)
  | none => false

/-- **EMBEDDING DIMENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted embeddingDimension_mem_NP :
    embeddingDimensionDec ∈ Cslib.Complexity.NP

/-- **VERTEX COVER reduces to EMBEDDING DIMENSION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [4];
Dewdney (1979). -/
public theorem_wanted vertexCoverDec_polyManyOneRed_embeddingDimension :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec embeddingDimensionDec

end MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension
