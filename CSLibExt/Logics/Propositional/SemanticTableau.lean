/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.TableauInfrastructure

/-!
# Propositional semantic tableaux

`propositionalTableau` supplies the rule table for the classical propositional calculus.
The infrastructure derives legal steps, finite and limit tableaux, maximality and proofs from
that table, with closure and strictness determined by the labelled tree and its expansion records.

## References

- Uwe Waldmann, *Automated Reasoning I*, Max Planck Institute for Informatics, winter term
  2019/2020, §3.18, pp. 95–96, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

/-- **Propositional semantic tableau.** The calculus uses parsed formulas over any atom type,
with no biconditional constructor. `Formula.evalBool` evaluates them by Boolean truth tables,
with $\top$ true and $\bot$ false. This rule table determines the legal expansions:

| Premise | Rule | Conclusions in order |
| --- | --- | --- |
| $\neg\neg F$ | unary | $F$ |
| $\neg\top$ | unary | $\bot$ |
| $\neg\bot$ | unary | $\top$ |
| $F \wedge G$ | alpha | $F$, $G$ |
| $\neg(F \vee G)$ | alpha | $\neg F$, $\neg G$ |
| $\neg(F \to G)$ | alpha | $F$, $\neg G$ |
| $\neg(F \wedge G)$ | beta | $\neg F$, $\neg G$ |
| $F \vee G$ | beta | $F$, $G$ |
| $F \to G$ | beta | $\neg F$, $G$ |

No rule applies to a literal or to $\top$ or $\bot$. `Calculus.Step` selects a leaf and a premise
on its root-to-leaf path, including the leaf itself. It appends a unary conclusion as one child,
alpha conclusions as a chain, or beta conclusions as siblings, and records the premise at the old
leaf. `Calculus.IsTableau` starts with a chain listing the members of the input set in any order
without duplicates, then takes finitely many (possibly zero) legal steps. For the empty set the
initial chain is just the unlabelled root. `Calculus.IsLimit` takes the union of the labels and
records of an infinite sequence starting at a finite tableau and taking one legal step at each
successor.

A branch is the path to a leaf or all the finite prefixes of an infinite path from the root.
It is closed if it contains $\bot$ or both $F$ and $\neg F$ for some formula $F$, and open
otherwise. A tableau is closed if all its branches are closed. `Calculus.IsProof` requires a
closed finite tableau for $\{\neg F\}$. `Calculus.BranchMaximal` requires each expandable formula
on the branch to have an expansion record there; `Calculus.Maximal` requires each branch to be
closed or maximal. `Tree.Strict` means no branch has two expansion sites for the same formula.

Source: Uwe Waldmann, *Automated Reasoning I*, §3.18, pp. 95–96,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
def propositionalTableau (Atom : Type*) : Calculus Atom where
  rule
    | .neg (.neg F) => some (.unary F)
    | .neg .top => some (.unary .bot)
    | .neg .bot => some (.unary .top)
    | .and F G => some (.alpha F G)
    | .neg (.or F G) => some (.alpha (.neg F) (.neg G))
    | .neg (.imp F G) => some (.alpha F (.neg G))
    | .neg (.and F G) => some (.beta (.neg F) (.neg G))
    | .or F G => some (.beta F G)
    | .imp F G => some (.beta (.neg F) G)
    | _ => none

/-- **Expansion rules of the propositional tableau.** The classical table selects the indicated
unary, alpha or beta rule exactly for the corresponding syntactic premises and conclusions. -/
theorem propositionalTableau_rule_eq_some_iff (F : Formula Atom) (r : Rule Atom) :
    (propositionalTableau Atom).rule F = some r ↔ match r with
    | .unary G => F = .neg (.neg G) ∨ (F = .neg .top ∧ G = .bot) ∨
        (F = .neg .bot ∧ G = .top)
    | .alpha G H => F = .and G H ∨ (∃ A B, F = .neg (.or A B) ∧ G = .neg A ∧ H = .neg B) ∨
        (∃ B, F = .neg (.imp G B) ∧ H = .neg B)
    | .beta G H => (∃ A B, F = .neg (.and A B) ∧ G = .neg A ∧ H = .neg B) ∨ F = .or G H ∨
        (∃ A, F = .imp A H ∧ G = .neg A) := by
  cases r <;> cases F with
  | neg F => cases F <;> simp [propositionalTableau, eq_comm, and_comm]
  | _ => simp [propositionalTableau, eq_comm, and_comm]

/-- **Formulas without a propositional tableau expansion.** The classical table has no rule
exactly for atoms, negated atoms, truth and falsum. -/
theorem propositionalTableau_rule_eq_none_iff (F : Formula Atom) :
    (propositionalTableau Atom).rule F = none ↔
      (∃ a, F = .atom a ∨ F = .neg (.atom a)) ∨ F = .top ∨ F = .bot := by
  cases F with
  | neg F => cases F <;> simp [propositionalTableau]
  | _ => simp [propositionalTableau]

end Cslib.Logic.PL.Tableau
