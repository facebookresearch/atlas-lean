/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.PDL.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Finset.Defs

/-!
# Noncompactness of propositional dynamic logic

The set `{⟨a*⟩p} ∪ {¬δₙ : n ∈ ℕ}` is finitely satisfiable but not satisfiable,
where `δ₀ = p` and `δₙ₊₁ = ⟨a⟩δₙ`.
-/

@[expose] public section

universe u v w

namespace Cslib.PDL.NoncompactnessWanted

/-- **Iterated diamonds.** `delta a p n` is the PDL formula `δₙ`: `δ₀ = p` and
`δₙ₊₁ = ⟨a⟩δₙ`, where `a` is an atomic program and `p` a propositional atom. -/
def delta {Atom : Type u} {Label : Type v} (a : Label) (p : Atom) :
    ℕ → Formula Atom Label
  | 0 => .atom p
  | n + 1 => Formula.dia (.atomic a) (delta a p n)

/-- **The noncompactness witness set.** The set `{⟨a*⟩p} ∪ {¬δₙ : n ∈ ℕ}` of PDL
formulas, where negation is `φ → ⊥`. -/
def noncompactSet {Atom : Type u} {Label : Type v} (a : Label) (p : Atom) :
    Set (Formula Atom Label) :=
  { Formula.dia (.star (.atomic a)) (.atom p) } ∪
    { φ | ∃ n : ℕ, φ = .imp (delta a p n) .bot }

/-- **Satisfiability of a set of PDL formulas.** A set `S` is satisfiable when all its
formulas hold at one common world of a single PDL model. Worlds range over an arbitrary
universe, so this covers every standard PDL model. -/
def IsSatisfiable {Atom : Type u} {Label : Type v} (S : Set (Formula Atom Label)) : Prop :=
  ∃ (World : Type w) (M : Model World Atom Label) (w : World),
    ∀ φ ∈ S, Sat M φ w

/-- **Noncompactness of propositional dynamic logic.** Let `a` be an atomic program and `p`
a propositional atom, with `δ₀ = p` and `δₙ₊₁ = ⟨a⟩δₙ`. The set `{⟨a*⟩p} ∪ {¬δₙ : n ∈ ℕ}`
is finitely satisfiable but not satisfiable: every finite subset holds at one common world
of some standard PDL model, while the whole set holds at no common world of any standard
PDL model. Finite subsets are presented as finsets, equivalent to finite sets by
`Set.Finite.exists_finset_coe`.

Sources: Cornell CS 6861, Handout B, *Propositional Dynamic Logic*, April 6, 2024, §3.1,
equation (1), p. 6, <https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf>;
D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §5.6,
equation (5.6.1), p. 181. -/
public theorem_wanted pdl_noncompactness {Atom : Type u} {Label : Type v} (a : Label)
    (p : Atom) :
    (∀ S₀ : Finset (Formula Atom Label),
      ↑S₀ ⊆ noncompactSet a p → IsSatisfiable (↑S₀ : Set (Formula Atom Label))) ∧
      ¬ IsSatisfiable (noncompactSet a p)

end Cslib.PDL.NoncompactnessWanted
