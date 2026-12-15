/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Heyting algebra semantics of intuitionistic propositional logic

A proposition over atoms `Atom` takes a value in a Heyting algebra once its atoms are assigned
values: falsum is bottom, and conjunction, disjunction and implication are infimum, supremum and
Heyting implication (`Proposition.heytingEval`). A proposition holds under an assignment when its
value is top (`Proposition.HeytingSatisfies`), and a set of propositions entails a proposition
when every assignment in every Heyting algebra in the universe of the atoms that makes the set
hold makes the proposition hold (`HeytingEntails`). In the frame of open sets of a topological
space, Heyting implication is the interior of the complement of the first set united with the
second (`opens_coe_himp`).

## References

* M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Studies in Logic
  and the Foundations of Mathematics 149, Elsevier, 2006, §2.4: Definition 2.4.1,
  Proposition 2.4.3, Definition 2.4.4 and Notation 2.4.5.
-/

@[expose] public section

namespace Cslib.Logic.PL

universe u

variable {Atom : Type u}

/-- **Heyting algebra value of a proposition.** Given an assignment `v` of the atoms to elements of
a Heyting algebra `H`, the value of a proposition is `v a` at an atom `a`, `⊥` at falsum, and the
infimum, the supremum and the Heyting implication of the values of its two parts at a conjunction,
a disjunction and an implication. -/
def Proposition.heytingEval {H : Type*} [HeytingAlgebra H] (v : Atom → H) :
    Proposition Atom → H
  | .atom a => v a
  | .falsum => ⊥
  | .and A B => A.heytingEval v ⊓ B.heytingEval v
  | .or A B => A.heytingEval v ⊔ B.heytingEval v
  | .imp A B => A.heytingEval v ⇨ B.heytingEval v

/-- **Heyting algebra satisfaction.** An assignment `v` of the atoms to elements of a Heyting
algebra satisfies a proposition `A` when the value of `A` under `v` is `⊤`. -/
def Proposition.HeytingSatisfies {H : Type*} [HeytingAlgebra H] (v : Atom → H)
    (A : Proposition Atom) : Prop :=
  A.heytingEval v = ⊤

/-- **Heyting algebra consequence.** A set `Γ` of propositions entails a proposition `A` when, for
every Heyting algebra `H` in the universe of the atoms and every assignment `v` of the atoms to
elements of `H`, if every proposition of `Γ` evaluates to `⊤` under `v`, then so does `A`. Here a
proposition's value interprets falsum as `⊥`, conjunction as `⊓`, disjunction as `⊔` and
implication as Heyting implication `⇨`. -/
def HeytingEntails (Γ : Set (Proposition Atom)) (A : Proposition Atom) : Prop :=
  ∀ (H : Type u) [HeytingAlgebra H] (v : Atom → H),
    (∀ B ∈ Γ, B.HeytingSatisfies v) → A.HeytingSatisfies v

/-- **Heyting implication of open sets.** In the frame of open sets of a topological space `X`,
the Heyting implication `a ⇨ b` of two open sets is the interior of the union of the complement
of `a` in `X` with `b`. -/
theorem opens_coe_himp {X : Type*} [TopologicalSpace X] (a b : TopologicalSpace.Opens X) :
    ((a ⇨ b : TopologicalSpace.Opens X) : Set X) = interior ((a : Set X)ᶜ ∪ b) := by
  rw [TopologicalSpace.Opens.coe_himp, Set.himp_def, Set.union_comm]

end Cslib.Logic.PL
