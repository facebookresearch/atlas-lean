/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Markov decision processes and end components

A Markov decision process has finite state and action sets, an initial state, labels, and a
partial probabilistic transition function under which every state has an enabled action. An end
component is a nonempty sub-MDP whose underlying graph is strongly connected: a part of the
process in which it is possible to remain forever once entered.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§3, Definitions 4 and 6, pp. 5–6)][forejt2011automated]
-/

@[expose] public section

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- A Markov decision process has finite state and action sets, an initial state, and a set of
labels at each state. Each state/action pair either is disabled or specifies a probability
distribution on successor states; every state has an enabled action. -/
structure MDP (S A AP : Type*) [Fintype S] [Fintype A] where
  initial : S
  transition : S → A → Option (PMF S)
  label : S → Set AP
  no_deadlocks : ∀ s, ∃ a p, transition s a = some p

/-- **End component.** For a Markov decision process `M`, a pair `(S', δ')` of a set `S'` of states
and a partial probabilistic transition function `δ'`, represented as `S → A → Option (PMF S)` and
defined only on `S'`, is an end component when:

* it is a sub-MDP of `M`: `S'` is nonempty, every state of `S'` has an action at which `δ'` is
  defined, and wherever `δ'(s', a)` is defined it equals `δ_M(s', a)` and gives positive
  probability only to states of `S'`;
* its underlying graph is strongly connected: for all `s, t ∈ S'` there is a path from `s` to `t`
  along edges `u → v` with `δ'(u, a)(v) > 0` for some action `a`.

The nonemptiness and enabled-action conditions read Definition 6 with Definition 4's assumption
that every state of an MDP has an enabled action, as the source's Example 2 does.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems* (§3, Definition 6, p. 6)][forejt2011automated]. -/
def IsEndComponent {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (S' : Set S) (δ' : S → A → Option (PMF S)) : Prop :=
  S'.Nonempty ∧
    (∀ s a, (δ' s a).isSome → s ∈ S') ∧
    (∀ s ∈ S', ∃ a, (δ' s a).isSome) ∧
    (∀ s a p, δ' s a = some p → M.transition s a = some p ∧ ∀ t, 0 < p t → t ∈ S') ∧
    ∀ s ∈ S', ∀ t ∈ S',
      Relation.ReflTransGen (fun u v => ∃ a p, δ' u a = some p ∧ 0 < p v) s t

/-- **Maximal end component.** An end component `(S', δ')` of `M` is maximal if no distinct end
component `(S'', δ'')` is defined wherever `δ'` is: whenever `δ'(s, a)` is defined, so is
`δ''(s, a)`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems* (§3, Definition 6, p. 6)][forejt2011automated]. -/
def IsMaximalEndComponent {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (S' : Set S) (δ' : S → A → Option (PMF S)) : Prop :=
  IsEndComponent M S' δ' ∧
    ¬ ∃ (S'' : Set S) (δ'' : S → A → Option (PMF S)),
      IsEndComponent M S'' δ'' ∧ (S'', δ'') ≠ (S', δ') ∧
        ∀ s a, (δ' s a).isSome → (δ'' s a).isSome

end Cslib.Probabilistic.MarkovDecisionProcessWanted
