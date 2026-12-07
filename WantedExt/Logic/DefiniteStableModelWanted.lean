/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Definite

@[expose] public section

namespace Cslib.LogicProgramming.DefiniteStableModelWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- Encode a finite ground normal program on natural-number atoms as a list of rules, each given
by its head, positive body and negative body. -/
noncomputable def toStableModelInstance (P : NormalProgram ℕ) :
    StableModelExistenceInstance :=
  P.toList.map fun r => (r.head, r.pos.toList, r.neg.toList)

/-- A definite finite ground program has exactly one stable model, its least Herbrand model.
Ground atoms use natural-number labels, as required by the stable-model representation;
finiteness is built into `NormalProgram`. Empty negative bodies make the reduct independent
of the candidate interpretation, so closure of the reduct at the empty interpretation gives
that unique model. The conversions preserve rule heads and positive bodies.

Sources: P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, 2004/05,
Theorems 2.22(iii) and 2.25(ii); M. Gelfond and V. Lifschitz, *The stable model semantics for
logic programming*, ICLP/SLP 1988, pp. 1070–1080, Sections 2–3. -/
theorem_wanted unique_stableModel_eq_leastModel (P : NormalProgram ℕ) (hP : P.IsDefinite) :
    let M := Cslib.Algorithms.SAT.Horn.close (reduct (toStableModelInstance P) ∅) ∅
    IsStableModel (toStableModelInstance P) M ∧
      (∀ N : Finset ℕ, IsStableModel (toStableModelInstance P) N → N = M) ∧
      (M : Set ℕ) = Cslib.LogicProgramming.leastModel P.toDefiniteClauses

end Cslib.LogicProgramming.DefiniteStableModelWanted
