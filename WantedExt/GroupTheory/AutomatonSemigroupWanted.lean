/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.AutomatonSemigroup
public import Mathlib.Computability.RE

@[expose] public section

namespace Cslib.Automata.AutomatonSemigroupWanted

/-- Defined outputs preserve length, and the domain is closed under taking prefixes. -/
def IsWordAction {A : Type*} (f : Function.End (Option (List A))) : Prop :=
  f none = none ∧ f (some []) = some [] ∧
    (∀ w v, f (some w) = some v → v.length = w.length) ∧
    (∀ w v u, f (some w) = some v → u <+: w →
      ∃ t, f (some u) = some t ∧ t <+: v)

/-- A row-major encoding of a table with `n + 1` states and `m` letters. Missing entries and
out-of-range successor or output indices are interpreted as missing transitions. -/
def decodeTable (n m : ℕ) (entries : List (Option (ℕ × ℕ))) :
    SynchronousAutomaton (Fin (n + 1)) (Fin m) where
  step q a := (entries[q.val * m + a.val]?).join.bind fun s =>
    if hq : s.1 < n + 1 then
      if ha : s.2 < m then some (⟨s.1, hq⟩, ⟨s.2, ha⟩) else none
    else none

/-- State and alphabet sizes, an encoded transition table, and two nonempty state words,
each encoded as a head and a tail. State indices are read modulo the number of states. -/
abbrev WordProblemInput :=
  ℕ × ℕ × List (Option (ℕ × ℕ)) × (ℕ × List ℕ) × (ℕ × List ℕ)

/-- Equality of the two nonempty products of partial state actions in the decoded table.
Equality includes the domains of definition. Every finite table with a nonempty state set
and every pair of nonempty state words has such an encoding. -/
def WordProblem (p : WordProblemInput) : Prop :=
  let T := decodeTable p.1 p.2.1 p.2.2.1
  let u := (p.2.2.2.1.1 :: p.2.2.2.1.2).map (Fin.ofNat (p.1 + 1))
  let v := (p.2.2.2.2.1 :: p.2.2.2.2.2).map (Fin.ofNat (p.1 + 1))
  (u.map T.stateAction).prod = (v.map T.stateAction).prod

/-- **Automaton semigroups and monoids.** The states of a finite deterministic synchronous
transducer with a nonempty state set act by partial length-preserving, prefix-compatible maps
on words. Their composition closure is the generated semigroup; admitting the empty product
gives the generated monoid. An abstract algebra is an automaton semigroup or monoid precisely
when it has such a presentation. Completeness is equivalent to a presentation by a Mealy
machine, and makes every generated action total. Each state's Mealy action uses `runOut`
from that state, independently of the machine's chosen start state. The alphabet may be empty.
Multiplication composes actions with the right factor acting first. Presentations quantify
semigroups and multiplicative equivalences, including for the monoid variants; when the source
is a monoid, these equivalences also preserve its identity.

There is a uniform algorithm deciding the word problem, given an encoded finite table and two
nonempty state words: `ComputablePred WordProblem`. It handles partial automata, including
equality of domains, and therefore also the complete Mealy case recalled by Gillibert.

Source: D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the
undecidability of problems related to freeness and finiteness", §2 and Remark 2.1,
arXiv:1712.07408v3, https://doi.org/10.1007/s11856-020-1972-5.
See also P. Gillibert, "The finiteness problem for automaton semigroups is undecidable",
introduction (word-problem decidability) and §2, arXiv:1304.2295v2,
https://doi.org/10.1142/S0218196714500015. -/
public theorem_wanted automaton_semigroups_and_monoids
    {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] (T : SynchronousAutomaton Q A) :
    T.transition.Deterministic ∧
    (∀ δ : SynchronousTransition Q A,
      δ.Deterministic ↔ ∃ U : SynchronousAutomaton Q A, U.transition = δ) ∧
    (∀ f ∈ T.generatedMonoid, IsWordAction f) ∧
    ((T.generatedMonoid : Set (Function.End (Option (List A)))) =
      {1} ∪ (T.generatedSemigroup : Set (Function.End (Option (List A))))) ∧
    (T.transition.Complete ↔
      ∃ M : MealyMachine Q A A, ∀ q a, T.step q a = some (M.step q a)) ∧
    (T.transition.Complete →
      ∀ f ∈ T.generatedMonoid, ∀ w, ∃ v, f (some w) = some v) ∧
    (∀ (M : MealyMachine Q A A), (∀ q a, T.step q a = some (M.step q a)) →
      ∀ q w, T.runOut q w = some (M.runOut q w)) ∧
    (∀ (S : Type*) (_ : Semigroup S) (withIdentity requireComplete : Bool),
      IsAutomatonAlgebra S withIdentity requireComplete ↔
        ∃ (Q' A' : Type) (_ : Finite Q') (_ : Nonempty Q') (_ : Finite A')
          (U : SynchronousAutomaton Q' A'),
          (requireComplete = true → U.transition.Complete) ∧
          (if withIdentity then Nonempty (S ≃* U.generatedMonoid)
            else Nonempty (S ≃* U.generatedSemigroup))) ∧
    ComputablePred WordProblem

end Cslib.Automata.AutomatonSemigroupWanted
