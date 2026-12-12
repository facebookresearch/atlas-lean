/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# ORIENTED k-COLORING: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.OrientedColoringWanted` use,
moved here so that their proofs can import them.

Fix an integer `k ≥ 4`. INSTANCE: an oriented graph `D`, that is, a digraph with no loops and
no pair of opposite arcs. QUESTION: does `D` have an oriented `k`-coloring, that is, a
homomorphism to some oriented graph on `k` vertices? Equivalently: a proper `k`-coloring of the
underlying graph such that all arcs between any two color classes go in the same direction.

The vertices of `D` are `0, ..., n - 1` and its arcs are a list of ordered pairs. A target is a
Mathlib `Digraph (Fin k)` with no loops and no pair of opposite arcs, and the coloring is a map
`c` from vertices to `Fin k` sending every arc `(u, v)` of `D` to an arc `(c u, c v)` of the
target (only the values of `c` on `0, ..., n - 1` matter). Since `c` is defined on all of `ℕ`, for
`k = 0` no map exists and `orientedColoringDec` rejects even the empty graph; the statements of
`OrientedColoringWanted` assume `4 ≤ k`.

Klostermeyer and MacGillivray prove that deciding whether an oriented graph has an oriented
`k`-coloring is polynomial for `k ≤ 3` and NP-complete for every fixed `k ≥ 4`, even for
connected inputs; Sopena's survey records the result in its section on complexity. Membership
in NP: the target and the coloring are a certificate.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
W. F. Klostermeyer and G. MacGillivray, "Homomorphisms and oriented colorings of equivalence
classes of oriented graphs", Discrete Mathematics 274 (2004), 161-172,
doi:10.1016/S0012-365X(03)00086-4;
É. Sopena, "Homomorphisms and colourings of oriented graphs: An updated survey", Discrete
Mathematics 339 (2016), 1993-2005, doi:10.1016/j.disc.2015.03.018 (its section on complexity
records the result).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientedColoring

/-- An instance: the number `n` of vertices and the arcs `(u, v)` of `D`. -/
abbrev OrientedColoringInstance := ℕ × List (ℕ × ℕ)

/-- Well-formedness of an instance: the arcs are distinct, join vertices `< n`, and `D` has no
loops and no pair of opposite arcs. -/
def WellFormed (i : OrientedColoringInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- **Feasible instances of ORIENTED k-COLORING.** Fix a natural number $k$. An instance $(n, A)$ is
feasible for ORIENTED $k$-COLORING when there are an oriented graph $T$ on $\{0, \dots, k-1\}$ (no
loops, and never arcs in both directions between two vertices) and a map $c$ from vertices to
$\{0, \dots, k-1\}$ such that every arc $(u, v)$ of $A$ is mapped to an arc $(c(u), c(v))$ of $T$
(Klostermeyer and MacGillivray 2004; Sopena 2016). As this library's encoding, $c$ is defined on all
of $\mathbb{N}$, not only on the vertices $< n$. -/
def OrientedColoringFeasible (k : ℕ) (i : OrientedColoringInstance) : Prop :=
  ∃ (T : Digraph (Fin k)) (c : ℕ → Fin k), (∀ a, ¬ T.Adj a a) ∧
    (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ ∀ e ∈ i.2, T.Adj (c e.1) (c e.2)

open Classical in
/-- ORIENTED k-COLORING, for the fixed `k`, as a decision problem over bitstrings. -/
noncomputable def orientedColoringDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OrientedColoringInstance) x with
  | some i => decide (WellFormed i ∧ OrientedColoringFeasible k i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.OrientedColoring
