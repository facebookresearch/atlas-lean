/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.TwoSAT.Basic
public import CSLibExt.AutomatedReasoning.Certificates.RupRat
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.Logic.RupConflictWanted

open Cslib.Logic.LegacyPL
open Cslib.Algorithms.SAT.TwoSAT (neg)

/-- A clause is unit when its set of literals is the singleton containing `l`,
allowing repeated literals. -/
def IsUnit (C : CNFClause) (l : Nat × Bool) : Prop :=
  l ∈ C ∧ ∀ k ∈ C, k = l

/-- A changing propagation step before conflict removes every occurrence of the
complement of a unit literal. The chosen unit clause is unchanged; satisfied
clauses are retained. -/
def UnitStep (F G : CNF) : Prop :=
  [] ∉ F ∧ ∃ l, (∃ C ∈ F, IsUnit C l) ∧
    G = F.map (fun C ↦ C.filter (· ≠ neg l)) ∧ G ≠ F

/-- The conjunction of negated clause literals, represented by unit clauses. -/
def negatedClause (C : CNFClause) : CNF :=
  C.map (fun l ↦ [neg l])

/-- AT in the literal-deletion formulation: finitely many propagation steps,
possibly zero, from the formula with the negated clause units reach an empty clause. -/
def UnitConflict (F : CNF) (C : CNFClause) : Prop :=
  ∃ G, Relation.ReflTransGen UnitStep (F ++ negatedClause C) G ∧ [] ∈ G

/-- **RUP and RAT clause specification.** Literal-deletion AT coincides with
`CNF.IsRUP`. Signed resolution removes the pivot from its clause and its
complement from the other parent. `CNFClause.resolvent` takes the positive parent
first, so the parents swap for a negative pivot. Pivoted `CNF.IsRAT` requires
pivot membership and AT for every resolvent with a formula clause containing
the complementary pivot. These AT obligations are equivalent to the LRAT
checker obligations on the clauses retaining the pivot. Logical equivalence
means identical models; satisfiability equivalence means both formulas are
satisfiable or both are unsatisfiable.

Clauses and formulas use the existing finite-list representation. Membership
describes their sets of literals, so repeated literals count as one when
recognizing units and every pivot occurrence is removed. `UnitStep` stops at
conflict or when no deletion changes the formula. The RUP bridge includes the
production propagation's deduplication and removal of satisfied clauses.

Sources: L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and
P. Schneider-Kamp, "Efficient certified RAT verification", CADE 2017,
LNCS 10395, Section 2, http://www.cs.cmu.edu/~mheule/publications/lrat.pdf;
M. Järvisalo, M. J. H. Heule and A. Biere, "Inprocessing rules", IJCAR 2012,
LNCS 7364, Section 2 and Definition 3,
http://fmv.jku.at/papers/JarvisaloHeuleBiere-IJCAR12.pdf. -/
public theorem_wanted rupRat_specification :
    (∀ (F : CNF) (C : CNFClause), UnitConflict F C ↔ F.IsRUP C) ∧
    (∀ (C D : CNFClause) (p : Nat × Bool), p ∈ C → neg p ∈ D →
      ∀ l : Nat × Bool,
        l ∈ (if p.2 then CNFClause.resolvent p.1 C D
          else CNFClause.resolvent p.1 D C) ↔
          (l ∈ C ∧ l ≠ p) ∨ (l ∈ D ∧ l ≠ neg p)) ∧
    (∀ (F : CNF) (C : CNFClause) (p : Nat × Bool),
      F.IsRAT C p ↔ p ∈ C ∧ ∀ D ∈ F, neg p ∈ D →
        UnitConflict F (if p.2 then CNFClause.resolvent p.1 C D
          else CNFClause.resolvent p.1 D C)) ∧
    (∀ (F : CNF) (C : CNFClause) (p : Nat × Bool), p ∈ C →
      ((∀ D ∈ F, neg p ∈ D →
        UnitConflict F (if p.2 then CNFClause.resolvent p.1 C D
          else CNFClause.resolvent p.1 D C)) ↔
        (∀ D ∈ F, neg p ∈ D → UnitConflict F (C ++ D.filter (· ≠ neg p))))) ∧
    (∀ F G : CNF, F.LogicallyEquivalent G ↔
      ∀ assignment : Nat → Bool, F.Satisfies assignment ↔ G.Satisfies assignment) ∧
    (∀ F G : CNF, F.SatEquivalent G ↔
      (CNFSat F ∧ CNFSat G) ∨ (¬ CNFSat F ∧ ¬ CNFSat G))

end Cslib.Logic.RupConflictWanted
