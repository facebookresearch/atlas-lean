/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.HeytingSemantics

/-!
# Tests for the Heyting algebra semantics of propositional logic

`A → A` evaluates to `⊤` in every Heyting algebra, so every assignment satisfies it and the
empty set entails it. The law of excluded middle at an atom fails in the three-element chain
`Fin 3`, a Heyting algebra that is not Boolean: with the atom at the middle element, its
negation is `⊥` and the disjunction is the middle element, not `⊤`.
-/

namespace Cslib.Logic.PLTests.HeytingSemantics

open Cslib.Logic.PL

example {Atom H : Type*} [HeytingAlgebra H] (v : Atom → H) (A : Proposition Atom) :
    (Proposition.imp A A).heytingEval v = ⊤ := by
  simp [Proposition.heytingEval]

example {Atom : Type} (A : Proposition Atom) : HeytingEntails ∅ (Proposition.imp A A) := by
  intro H _ v _
  simp [Proposition.HeytingSatisfies, Proposition.heytingEval]

-- Excluded middle at the atom `()`, valued in `Fin 3` at the middle element.
example :
    ¬ (Proposition.or (.atom ()) (.imp (.atom ()) .falsum)).HeytingSatisfies
      (fun _ : Unit => (1 : Fin 3)) := by
  show ¬ ((1 : Fin 3) ⊔ ((1 : Fin 3) ⇨ ⊥) = ⊤)
  decide

end Cslib.Logic.PLTests.HeytingSemantics
