/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.QueryDeterminacy

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Finite determinacy is strictly weaker than unrestricted determinacy for conjunctive
queries.** There are a schema `S`, a finite set `Qs` of conjunctive queries with constants
admissible over `S`, and a conjunctive query `Q0` admissible over `S` such that `Qs`
finitely determines `Q0` but does not determine it:
`∃ S Qs Q0, FinitelyDetermines S Qs Q0 ∧ ¬ Determines S Qs Q0`.

Source: T. Gogacz and J. Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite
Determinacy Is Undecidable", PODS 2016, pp. 121–134, https://doi.org/10.1145/2902251.2902288;
Section VII, "A separating example", of arXiv:1512.01681v1, https://arxiv.org/abs/1512.01681v1,
whose views and query are the witness. -/
public theorem_wanted exists_finitelyDetermines_not_determines :
    ∃ (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
      (Q0 : {Q : Query // Q.Admissible S}),
      FinitelyDetermines S Qs Q0 ∧ ¬ Determines S Qs Q0

end Cslib.Databases.ConjunctiveQueries.WithConstants
