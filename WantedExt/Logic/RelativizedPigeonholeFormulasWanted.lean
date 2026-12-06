/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.RelativizedPigeonhole

@[expose] public section

namespace Cslib.Logic.LegacyPL.RelativizedPigeonholeFormulasWanted

open RelativizedPigeonhole

/-- For `2 ≤ k ≤ n`, the relativized pigeonhole formulas `wide k n` and `narrow k n`
are unsatisfiable. The five wide clause families are those of (3.1a)–(3.1e); the narrow
families are those of (3.2a)–(3.2j), with clauses of width at most three kept unchanged.
Splitting implies the original clause, and every model of the narrow formula satisfies the
wide formula. The narrow formula has width at most three, at most `6 * n * n` distinct
variables, and at most `6 * (k * n * n)` clause occurrences, giving the uniform bounds
`O(n²)` and `O(k n²)`.

The imported encodings use zero-based indices and auxiliary chains, and one `pairVar v v'`
shared across all holes for each ordered pair of distinct resting places. Marking is a
superset of the occupied range; the clauses do not require exactly one choice per row.

Source: A. Atserias, M. Lauria and J. Nordström, "Narrow proofs may be maximally long",
ACM Transactions on Computational Logic 17(3), 2016, doi:10.1145/2898435, §3.1,
https://arxiv.org/abs/1409.2731v1. -/
public theorem_wanted formulas_holds (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ¬ CNFSat (wide k n) ∧
    (n ≤ 3 → narrowPlacements k n = placements k n) ∧
    (k ≤ 3 → narrowHoles k n = holes k n) ∧
    (∀ (aux : ℕ → ℕ) (clause : CNFClause) (assignment : ℕ → Bool),
      (splitClause aux clause).Satisfies assignment → clause.Satisfies assignment) ∧
    (∀ assignment : ℕ → Bool,
      (narrow k n).Satisfies assignment → (wide k n).Satisfies assignment) ∧
    ¬ CNFSat (narrow k n) ∧
    (∀ clause ∈ narrow k n, clause.length ≤ 3) ∧
    (narrow k n).vars.card ≤ 6 * n * n ∧
    (narrow k n).length ≤ 6 * (k * n * n)

end Cslib.Logic.LegacyPL.RelativizedPigeonholeFormulasWanted
