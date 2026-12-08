/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- List representation of a finite ground normal program for the Gelfond–Lifschitz reduct. -/
noncomputable def toStableModelInstance (P : NormalProgram ℕ) : StableModelExistenceInstance :=
  P.toList.map fun r => (r.head, r.pos.toList, r.neg.toList)

/-- Every stable model of a finite ground normal logic program is an inclusion-minimal model
of that program, among arbitrary sets of atoms. Atoms are labelled by natural numbers to use
the existing stable-model representation; `toStableModelInstance` lists the same rules and
bodies, and `IsStableModel` computes the least model of their Gelfond–Lifschitz reduct.

The converse fails: with `p = 0`, `q = 1`, and `r = 2`, the program `p ← not q`, `q ← not r`
has exactly the minimal models `{q}` and `{p, r}`, and its only stable model is `{q}`.

Sources: M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming",
ICLP/SLP 1988, pp. 1070–1080, Theorem 1 (https://www.cs.utexas.edu/~vl/papers/stable.ps);
V. Lifschitz, "Foundations of logic programming", 1996, Proposition 3.18 and example (49)
(https://www.cs.utexas.edu/~vl/papers/flp.ps); P. Hitzler, "Operator-based semantics for logic
programs", TU Dresden lecture notes, 2004/05, Theorem 2.22(ii)
(https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf). -/
public theorem_wanted isMinimalModel_of_isStableModel :
    (∀ (P : NormalProgram ℕ) (M : Finset ℕ),
      IsStableModel P.toStableModelInstance M → Minimal P.IsModel (M : Set ℕ)) ∧
    (let P₀ : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}
     Minimal P₀.IsModel ({1} : Set ℕ) ∧
     Minimal P₀.IsModel ({0, 2} : Set ℕ) ∧
     IsStableModel P₀.toStableModelInstance ({1} : Finset ℕ) ∧
     ¬IsStableModel P₀.toStableModelInstance ({0, 2} : Finset ℕ) ∧
     (∀ I : Set ℕ, Minimal P₀.IsModel I → I = {1} ∨ I = {0, 2}) ∧
     (∀ M : Finset ℕ, IsStableModel P₀.toStableModelInstance M → M = {1}))

end Cslib.LogicProgramming.NormalProgram
