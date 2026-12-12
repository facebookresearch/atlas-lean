/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics

namespace WantedExt.Logic.ClarkCompletionWanted

open Cslib.LogicProgramming

open Classical in
/-- Clark completion of a finite ground normal program over the finite ambient atom set `A`.
Propositional formulas are represented semantically as predicates on interpretations `Set α`.
The completion contains exactly the equivalences between each atom in `A` and the disjunction
of the bodies of rules with that head. `GroundRule.BodyHolds` interprets positive body atoms
conjunctively and negation as failure as classical negation. The existential disjunction is
false when there is no rule with the given head, including atoms of `A` outside `P.heads`.

Sources: V. Lifschitz, *Foundations of logic programming* (1996), §3.8, pp. 37–38,
https://www.cs.utexas.edu/~vl/papers/flp.ps; E. Erdem and V. Lifschitz,
*Tight logic programs* (2003), §3, p. 5, https://arxiv.org/abs/cs/0302038. -/
public def_wanted clark_completion {α : Type*} (P : NormalProgram α) (A : Finset α)
    (hPA : P.atoms ⊆ A) :
    { Γ : Finset (Set α → Prop) //
      ∀ φ, φ ∈ Γ ↔ ∃ a ∈ A,
        φ = fun I => (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I) }

end WantedExt.Logic.ClarkCompletionWanted
