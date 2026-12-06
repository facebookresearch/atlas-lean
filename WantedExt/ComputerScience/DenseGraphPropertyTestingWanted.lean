/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Cslib.Algorithms.PropertyTesting

open Cslib.Crypto.Framework
open scoped ENNReal

/-- The deterministic adjacency oracle of a simple graph on `Fin n`. -/
noncomputable def denseGraphAdjacencyOracle (n : ℕ) (G : SimpleGraph (Fin n)) :
    Fin n × Fin n → Bool := by
  classical
  exact fun uv => decide (G.Adj uv.1 uv.2)

/-- The number of unordered vertex pairs whose edge status differs between two graphs. -/
noncomputable def denseGraphEditDistance (n : ℕ) (G H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((G.edgeFinset \ H.edgeFinset) ∪ (H.edgeFinset \ G.edgeFinset)).card

/-- Every property member on the same vertex set requires more than `ε * n²` edge edits. -/
def denseGraphFar (n : ℕ) (P : Set (SimpleGraph (Fin n))) (ε : ℝ)
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H ∈ P, ε * (n : ℝ) ^ 2 < (denseGraphEditDistance n G H : ℝ)

/-- **Property testing in the dense graph model.** The wanted data is a predicate on families
of simple graphs on `Fin n`, together with its defining characterization. A family is a graph
property when membership is invariant under graph isomorphism. It is testable with one-sided
error when, for each positive proximity `ε`, there is a query bound `q` independent of `n` and,
for every `n`, a randomized adaptive adjacency-oracle tester. Every execution in its support
makes at most `q` queries. Property members are accepted with probability `1`; graphs requiring
strictly more than `ε * n²` unordered edge edits to reach every property member are rejected
with probability at least `2/3`.

The positive proximity parameter follows the standard property-testing convention. No upper
bound on `ε` or lower bound on `n` is imposed. Randomness is sampled as a distribution over
adaptive oracle computations before accessing the graph; the adjacency answers themselves are
deterministic. The distribution may depend on the fixed property, `ε`, and `n`, but not on the
input graph. Local computation is uncharged, and the cost is the length of the actual query
list. `true` means acceptance and `false` rejection. This specifies a definition; it does not
assert that every graph property is testable.

Sources: O. Goldreich, S. Goldwasser and D. Ron, "Property Testing and Its Connection to Learning
and Approximation", Journal of the ACM 45(4), 1998; O. Goldreich, *Introduction to Property
Testing*, Cambridge University Press, 2017. ATLAS, "Property testing in the dense graph model".
-/
def_wanted denseGraphPropertyTesting :
    { testable : ((n : ℕ) → Set (SimpleGraph (Fin n))) → Prop //
      ∀ P, testable P ↔
        (∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
          Nonempty (G ≃g H) → (G ∈ P n ↔ H ∈ P n)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ n : ℕ,
          ∃ A : PMF (OracleComp (Fin n × Fin n) Bool Bool),
            (∀ (G : SimpleGraph (Fin n)) (c : OracleComp (Fin n × Fin n) Bool Bool),
              c ∈ A.support → (OracleComp.queries (denseGraphAdjacencyOracle n G) c).length ≤ q) ∧
            (∀ G ∈ P n, (A.map (OracleComp.run (denseGraphAdjacencyOracle n G))) true = 1) ∧
            (∀ G : SimpleGraph (Fin n), denseGraphFar n (P n) ε G →
              (2 / 3 : ℝ≥0∞) ≤ (A.map (OracleComp.run (denseGraphAdjacencyOracle n G))) false) }

end Cslib.Algorithms.PropertyTesting
