/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic

public section

universe u

namespace Cslib.ProgramSynthesis.ICE

/-- **State ICE samples and consistency.** For an arbitrary state domain and a concept class
of sets of states, specify target correctness, finite samples drawn from the target, and
sample consistency. Positive states must be included, negative states excluded, and directed
implications must preserve membership. Correctness and consistency include membership in the
concept class.

For safety invariants, the target's positive states are entry states, its negative states
are bad states, and its implications are transitions. Sample consistency checks the finite
sample; target correctness checks the full target.

Source: Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider,
[ICE: A Robust Framework for Learning Invariants](https://madhu.cs.illinois.edu/CAV14ice.pdf),
CAV 2014, §3, “ICE-learning”, “Iterative ICE-learning”, and “Convergence” before Lemma 1. -/
def_wanted iceSampleAndConsistency (D : Type u) (conceptClass : Set (Set D))
    (P N : Set D) (R : Set (D × D)) :
    { predicates :
        (Set D → Prop) ×
        (Set D → Set D → Set (D × D) → Prop) ×
        (Set D → Set D → Set (D × D) → Set D → Prop) //
      let correct := predicates.1
      let isSample := predicates.2.1
      let consistent := predicates.2.2
      (∀ H : Set D, correct H ↔
        H ∈ conceptClass ∧ P ⊆ H ∧ N ∩ H = ∅ ∧
          ∀ x y : D, (x, y) ∈ R → x ∈ H → y ∈ H) ∧
      (∀ (E C : Set D) (I : Set (D × D)), isSample E C I ↔
        E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ P ∧ C ⊆ N ∧ I ⊆ R) ∧
      (∀ (E C : Set D) (I : Set (D × D)) (H : Set D), consistent E C I H ↔
        isSample E C I ∧ H ∈ conceptClass ∧ E ⊆ H ∧ C ∩ H = ∅ ∧
          ∀ x y : D, (x, y) ∈ I → x ∈ H → y ∈ H) }

end Cslib.ProgramSynthesis.ICE
