/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
import Mathlib.Tactic

/-! # Which experiments identify a nondeterministic transition? -/

@[expose] public section
namespace SubsetProbes

/-- **Expose one letter's unknown transition relation as an NFA for subset experiments.**
There is just one letter. Initial and final sets are irrelevant: each experiment supplies
its own active set and observes the entire set reached after one letter.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.5, proof of Theorem 2.5.1, pp. 42–43,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This isolates the
subset update in the determinization proof. -/
def machine {Q : Type*} (R : Q → Set Q) : NFA Unit Q := ⟨fun q _ => R q,∅,∅⟩

/-- **Universal identification by active-set probes requires every singleton probe.**
Fix any family of allowed input subsets. Two arbitrary transition tables agreeing on all
reported successor sets must coincide exactly when every singleton belongs to the family.
Indeed, after omitting the probe at $q$, even observing every other subset cannot separate
a table which always leads to $q$ from the same table with the $q$-row emptied. This is
about learning arbitrary tables, not distinguishing a fixed pair known in advance.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.5, proof of Theorem 2.5.1, pp. 42–43,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text takes unions
of NFA successors. The indistinguishable pair and sharp probe requirement are derived here for
full observations of that update. -/
theorem identifies {Q : Type*} (P : Set (Set Q)) :
    (∀ R S : Q → Set Q, (∀ U ∈ P, (machine R).stepSet U ()=(machine S).stepSet U ()) → R=S) ↔
    ∀ q : Q, {q} ∈ P := by
  classical
  constructor
  · intro all q; by_contra miss
    let R : Q → Set Q := fun _ => {q}
    let S : Q → Set Q := fun p => if p=q then ∅ else {q}
    have eq := all R S (by
      intro U hU; ext v; simp only [NFA.mem_stepSet,machine,R,S]
      constructor
      · rintro ⟨p,hp,e⟩; have other : ∃ z ∈ U, z≠q := by
          by_contra! neg; apply miss; suffices U={q} by simpa [←this] using hU
          ext z; constructor
          · exact fun h => neg z h
          · intro h; have hq := neg p hp; simpa [Set.mem_singleton_iff.mp h,hq] using hp
        obtain ⟨z,hz,neq⟩ := other; exact ⟨z,hz,by simpa [neq] using e⟩
      · rintro ⟨z,hz,e⟩; exact ⟨z,hz,by split at e <;> simp_all⟩)
    have bad := congrFun eq q; simp [R,S] at bad
  · intro hs R S obs; funext q; simpa [machine] using obs {q} (hs q)

end SubsetProbes
