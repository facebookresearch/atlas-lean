/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Defs.Unbundled

public section

namespace Cslib.Argumentation

/-- **Abstract argumentation frameworks and admissible sets.** For an arbitrary type of
arguments and directed attack relation, construct the predicates for set attack,
conflict-freeness, acceptability, admissibility and preferred extensions. A set attacks an
argument when one of its members does; it is conflict-free when none of its members attack
each other, including themselves. An argument is acceptable relative to a set when that set
attacks every attacker of the argument. An admissible set is conflict-free and makes every
member acceptable relative to itself. Preferred extensions are inclusion-maximal admissible
sets. The empty set is admissible. No finiteness or finitary assumption is imposed.

Source: P. M. Dung, "On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games", Artificial Intelligence
77(2) (1995), 321–357, §2, Definitions 2, 5–7 and Remark 4,
doi:10.1016/0004-3702(94)00041-X. -/
def_wanted argumentationFrameworkSemantics (Argument : Type*)
    (attacks : Argument → Argument → Prop) :
    Σ setAttacks : Set Argument → Argument → Prop,
    Σ conflictFree : Set Argument → Prop,
    Σ acceptable : Argument → Set Argument → Prop,
    Σ admissible : Set Argument → Prop,
    { preferred : Set Argument → Prop //
      (∀ (S : Set Argument) (b : Argument),
        setAttacks S b ↔ ∃ a ∈ S, attacks a b) ∧
      (∀ S : Set Argument,
        conflictFree S ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ attacks a b) ∧
      (∀ (a : Argument) (S : Set Argument),
        acceptable a S ↔ ∀ b : Argument, attacks b a → setAttacks S b) ∧
      (∀ S : Set Argument,
        admissible S ↔ conflictFree S ∧ ∀ a ∈ S, acceptable a S) ∧
      (∀ S : Set Argument, preferred S ↔ Maximal admissible S) ∧
      admissible ∅ }

end Cslib.Argumentation
