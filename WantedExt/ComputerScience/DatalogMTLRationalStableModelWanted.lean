/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.DatalogMTL.BoundedData
public import CSLibExt.Computability.Decidability.Basic

/-!
# Undecidable stable model existence for rational-time propositional DatalogMTL

P. A. Wałęga, D. J. Tena Cucala, B. Cuenca Grau and E. V. Kostylev, *The Stable Model
Semantics of Datalog with Metric Temporal Operators*, Theory and Practice of Logic Programming
24(1), pp. 22–56, 2024, DOI 10.1017/S1471068423000315. Theorem 4.1, pp. 9–12 of
arXiv:2306.07625v1, fixes a program before varying the bounded dataset; in the reduction,
halting corresponds to nonexistence of a stable model. The timeline here is the rationals.
-/

@[expose] public section

namespace Cslib.Databases.DatalogMTL

/-- For some fixed finite propositional forward-propagating DatalogMTL program with default
negation, stable model existence over the rational timeline is undecidable on bounded datasets.
Only the dataset is input to the machine. Invalid dataset encodings are rejected. -/
public theorem_wanted exists_forward_not_tm2Decidable_hasStableModelOn :
    ∃ P : List Rule, (∀ r ∈ P, r.Forward) ∧ ¬ Cslib.Decidability.TM2Decidable (HasStableModelOn P)

end Cslib.Databases.DatalogMTL
