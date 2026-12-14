/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Certificates.RatSatisfiability

/-!
# Tests for adding RAT clauses

A clause that is RAT on a literal can be added without changing satisfiability; with no clause
of the formula containing the complement, membership of the pivot suffices.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF

namespace CSLibExtTest.AutomatedReasoning.Certificates.RatSatisfiabilityTests

example (F : CNF) (C : CNFClause) (p : Nat × Bool) (h : F.IsRAT C p) (hF : CNFSat F) :
    CNFSat (C :: F) :=
  (cnfSat_cons_iff_of_isRAT h).2 hF

/-- `x₀` is RAT on itself with respect to `[[x₁]]`, which has no clause containing `¬x₀`. -/
example : CNFSat ([(0, true)] :: [[(1, true)]]) :=
  (cnfSat_cons_iff_of_isRAT (p := (0, true))
    ⟨by simp, fun D hD hmem => by simp_all⟩).2 ⟨fun _ => true, by simp⟩

end CSLibExtTest.AutomatedReasoning.Certificates.RatSatisfiabilityTests
