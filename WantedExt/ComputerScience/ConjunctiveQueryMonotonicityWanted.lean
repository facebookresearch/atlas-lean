/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ConjunctiveQueriesConstants

/-!
# Conjunctive queries are monotone

Every conjunctive query is monotone in its database: growing the database can only
grow the answer set. This is Corollary 13.7 (p. 105) of M. Arenas, P. Barceló,
L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*,
preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>.
-/

public section

namespace WantedExt.ComputerScience.ConjunctiveQueryMonotonicityWanted

open Cslib.Databases.ConjunctiveQueries

/-- **Conjunctive queries are monotone.** Every conjunctive query with constants `Q`
is monotone in its database: for all databases `D ⊆ D'`, every answer of `Q` on `D`
is an answer of `Q` on `D'`. Database inclusion is pointwise, `∀ r, D r ⊆ D' r`;
answer-set inclusion is `WithConstants.answers D Q ⊆ WithConstants.answers D' Q`.

No admissibility hypothesis is needed: the claim holds for every query, including ones
with an empty body, head constants, or head variables missing from the body. Databases
range over all `DB`s, which assign facts to every relation name, so the source's "over
its schema" imposes no further condition; constant-free queries are included via the
`WithConstants.ofCQ` embedding.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database
Theory: Querying Data*, preliminary version of 19 August 2022, Corollary 13.7
(p. 105), <https://github.com/pdm-book/community>. -/
theorem_wanted conjunctiveQuery_answers_monotone (Q : WithConstants.Query) (D D' : DB)
    (h : ∀ r, D r ⊆ D' r) : WithConstants.answers D Q ⊆ WithConstants.answers D' Q

end WantedExt.ComputerScience.ConjunctiveQueryMonotonicityWanted
