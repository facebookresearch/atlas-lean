/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.FiniteAlphabetTM2
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Bits

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.BinaryMultigraphApproximateCounting

open scoped BigOperators

structure Input where
  order : ℕ
  records : List (ℕ × ℕ × ℕ)
  valid : ∀ e ∈ records, e.1 < e.2.1 ∧ e.2.1 < order
  distinct : (records.map (fun e => (e.1, e.2.1))).Nodup

def multiplicity (x : Input) (i j : ℕ) : ℕ :=
  ((x.records.filter (fun e => e.1 = i ∧ e.2.1 = j)).map (fun e => e.2.2)).sum

def encodeNat (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length false ++ [true] ++ Nat.bits n

def encodeInput (x : Input) : List Bool :=
  encodeNat x.order ++ encodeNat x.records.length ++
    x.records.flatMap (fun e => encodeNat e.1 ++ encodeNat e.2.1 ++ encodeNat e.2.2)

noncomputable def weightedMatchingCount (x : Input) : ℕ := by
  classical
  exact ∑ M ∈ Finset.univ.filter
      (fun M : (SimpleGraph.completeGraph (Fin x.order)).Subgraph => M.IsPerfectMatching),
    ∏ e ∈ Finset.univ.filter
      (fun e : Fin x.order × Fin x.order => e.1 < e.2 ∧ M.Adj e.1 e.2),
      multiplicity x e.1.val e.2.val

/-- **Deterministic approximate counting in binary multigraphs.** An input consists of a
natural order `n` and a list of triples `(i, j, w)` with `i < j < n`, natural multiplicities,
and distinct endpoint pairs. Missing pairs have multiplicity zero. Let `Z` be the sum over
perfect matchings of the complete simple graph on `Fin n` of the product of the chosen
pairs' multiplicities. At order zero the empty matching contributes one, so `Z = 1`.

The input encoding concatenates the encodings of the order, record count, and successive
triples. Each natural is encoded by as many zero bits as its `Nat.bits` payload has bits,
then one bit, then that payload in low-to-high order.

There exist a single function `A : Input → ℕ`, a finite-alphabet TM2 polynomial-time
computation of `A` with this input encoding and unframed `Nat.bits` output, and a polynomial
`P : Polynomial ℕ`, independent of the machine's time polynomial, such that for every input
`x` the output length is at most `P.eval (encodeInput x).length`,
`A x ≤ Z x ≤ 2 ^ (9 * x.order) * A x`, and `A x = 0 ↔ Z x = 0`.

Sources: [Comparator statement and weighted matching count, framing, and polynomial bounds]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinaryMatching.lean#L31-L73)
and [formalization scope]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/113.md). -/
public theorem_wanted deterministic_approximate_counting :
    ∃ A : Input → ℕ,
      Nonempty (Cslib.Complexity.FiniteAlphabetTM2ComputableInPolyTime encodeInput Nat.bits A) ∧
      ∃ P : Polynomial ℕ, ∀ x : Input,
        (Nat.bits (A x)).length ≤ P.eval (encodeInput x).length ∧
        A x ≤ weightedMatchingCount x ∧
        weightedMatchingCount x ≤ 2 ^ (9 * x.order) * A x ∧
        (A x = 0 ↔ weightedMatchingCount x = 0) ∧
        (x.order = 0 → weightedMatchingCount x = 1)

end MetaMathlibExt.Complexity.KeyTheorems.BinaryMultigraphApproximateCounting
