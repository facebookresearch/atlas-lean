/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Rel

namespace Cslib

/-- The semantic strongest postcondition of `P` for the execution relation `R`, as a set `Q`
of final stores: `t ∈ Q` exactly when some initial store `s` satisfies `P` and `R s t`.
For a program, take `R` to be its denotation; for IMP this relates initial and final stores
of terminating runs. A final store with no such predecessor is excluded, and if there is
no `R`-execution from `P`, `Q` is empty. Assertions are arbitrary semantic predicates;
no expressibility in a particular assertion language is assumed.

Source: Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, clauses (i) and (ii) and their combined relational equation,
<https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>. -/
def_wanted finalStateStrongestPostcondition (Store : Type*) (R : Rel Store Store)
    (P : Set Store) :
    {Q : Set Store // ∀ t : Store, t ∈ Q ↔ ∃ s : Store, s ∈ P ∧ R s t}

end Cslib
