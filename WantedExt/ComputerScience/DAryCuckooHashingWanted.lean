/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.DAryCuckooHashing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

open scoped ENNReal

/-- **d-ary cuckoo hashing and its hashing graph.** For an arbitrary universe `U`, a finite set `X`
of `n` keys, a nonempty finite table `Y` of `m` slots, load factor `c = n/m`, and `d ≥ 2`,
the restrictions of the hash functions to `X` are sampled independently and uniformly
from all maps `↥X → Y`. The hypothesis `independent_uniform` specifies their product joint
law; `sample` requires the restriction of `h : Fin d → U → Y` to lie in its support.

The hashing graph is bipartite on the tagged copies of `X` and `Y`, with an edge from
`x` to `y` exactly when some `h i x = y`. Valid assignments are precisely matchings
saturating `X`; unused slots need not be matched. Query scans only candidate slots, and
deletion clears the found slot. Under `IsAssignment` and `Represents` together, these
operations find exactly the stored keys and remove exactly the queried key. Every query examines at most `d` slots.

In the unit-cost RAM model, hash evaluation, slot read, key comparison and slot write
each have constant cost. The charged query cost is `d + 2 * examinations ≤ 3*d`;
deletion costs at most `4*d`, uniformly over all tables and keys, giving worst-case
`O(d)`. Candidate enumeration and scan administration also take constant work per
candidate; `Function.update` models one mutable slot write, not copying the table.

Only the stored key set must be finite; the ambient universe need not be. Nonemptiness
of `Y` ensures `m > 0` and a nonempty finite space of hash restrictions. Decidable equality
on keys and slots supplies the comparisons and slot update used by the operations.

Sources: Fotakis, Pagh, Sanders and Spirakis, "Space Efficient Hash Tables with Worst
Case Constant Access Time", Theory of Computing Systems 38(2), 2005; Pagh and Rodler,
"Cuckoo Hashing", Journal of Algorithms 51(2), 2004; Bell and Frieze, "O(1) Insertion
for Random Walk d-ary Cuckoo Hashing up to the Load Threshold", FOCS 2024,
arXiv:2401.14394. -/
theorem_wanted dAryCuckooHashing_specification {U Y : Type*}
    [DecidableEq U] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (X : Finset U) (n m : ℕ) (keys_card : X.card = n) (slots_card : Fintype.card Y = m)
    (c : ℝ) (load_factor : c = (n : ℝ) / m) (d : ℕ) (arity : 2 ≤ d)
    (hashLaw : PMF (Fin d → ↥X → Y))
    (independent_uniform : ∀ f, hashLaw f =
      (Fintype.card (↥X → Y) : ℝ≥0∞)⁻¹ ^ d)
    (h : Fin d → U → Y) (sample : (fun i (x : ↥X) => h i x) ∈ hashLaw.support) :
    (hashingGraph X h).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (∀ (x : ↥X) (y : Y),
      (hashingGraph X h).Adj (.inl x) (.inr y) ↔ ∃ i, h i x = y) ∧
    ((∃ a : ↥X → Y, IsAssignment X h a) ↔
      ∃ M : (hashingGraph X h).Subgraph,
        M.IsMatching ∧ ∀ x : ↥X, Sum.inl x ∈ M.support) ∧
    (∀ a : ↥X → Y, IsAssignment X h a ↔
      ∃ M : (hashingGraph X h).Subgraph, M.IsMatching ∧
        ∀ x : ↥X, M.Adj (.inl x) (.inr (a x))) ∧
    (∀ (slots : Y → Option U) (k : U),
      (query h slots k).2 ≤ d ∧
      d + 2 * (query h slots k).2 ≤ 3 * d ∧
      (delete h slots k).2 ≤ 4 * d) ∧
    (∀ (a : ↥X → Y) (slots : Y → Option U),
      IsAssignment X h a → Represents X a slots → ∀ k : U,
        ((query h slots k).1.isSome ↔ k ∈ X) ∧
        ∀ y : Y, (delete h slots k).1 y =
          if slots y = some k then none else slots y)

end Cslib.Algorithms.Lean.DAryCuckooHashing
