/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.SpecialSets
public import CSLibExt.Computability.Decidability.TuringReducible
public import Mathlib.Computability.Reduce

@[expose] public section

set_option autoImplicit false

namespace Cslib.MyhillCreativeWanted

/-- **m-complete for the recursively enumerable sets.** A set `C` of natural
numbers is m-complete when `C` is recursively enumerable and every
recursively enumerable `B : ℕ → Prop` many-one reduces to `C`. -/
def ManyOneComplete (C : ℕ → Prop) : Prop :=
  REPred C ∧ ∀ B : ℕ → Prop, REPred B → ManyOneReducible B C

/-- **1-complete for the recursively enumerable sets.** A set `C` of natural
numbers is 1-complete when `C` is recursively enumerable and every
recursively enumerable `B : ℕ → Prop` one-one reduces to `C`. -/
def OneOneComplete (C : ℕ → Prop) : Prop :=
  REPred C ∧ ∀ B : ℕ → Prop, REPred B → OneOneReducible B C

/-- **Myhill's characterization of creative sets.** For a recursively
enumerable set `C ⊆ ℕ`, the following are equivalent: (a) `C` is creative:
there is a total computable `q : ℕ → ℕ` such that for every `e`, if `W_e`
and `C` are disjoint then `q e ∉ C` and `q e ∉ W_e`, where `W_e` is
`Cslib.Decidability.enumRE e`; (b) `C` is one-one equivalent to the halting
set `K`, the library's `Cslib.Decidability.haltingSet` (codes halting on
`0`); (c) `C` is 1-complete; (d) `C` is m-complete.

Source: A. Miller, *Lecture notes in Recursion Theory*, University of
Wisconsin, 2008,
`https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf`, Section 14,
Definitions 14.1 and 14.2 and Theorem 14.3 (Myhill), and Section 11,
Theorem 11.1 (Myhill's isomorphism theorem). -/
theorem_wanted myhill_creative :
  ∀ {C : ℕ → Prop}, REPred C →
    ((∃ q : ℕ → ℕ, Computable q ∧
        ∀ e, (∀ n, Cslib.Decidability.enumRE e n → ¬ C n) →
          ¬ C (q e) ∧ ¬ Cslib.Decidability.enumRE e (q e)) ↔
        OneOneEquiv C Cslib.Decidability.haltingSet) ∧
      (OneOneEquiv C Cslib.Decidability.haltingSet ↔ OneOneComplete C) ∧
      (OneOneComplete C ↔ ManyOneComplete C)

end Cslib.MyhillCreativeWanted
