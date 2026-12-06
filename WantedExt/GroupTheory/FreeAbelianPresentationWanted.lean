/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

open scoped commutatorElement

namespace MathlibExt.GroupTheory.FreeAbelianPresentationWanted

/-- For every natural number `n`, including zero, the group presented by generators `aᵢ`
indexed by `Fin n` and relators `[aᵢ, aⱼ] = aᵢ aⱼ aᵢ⁻¹ aⱼ⁻¹` for `i < j` is isomorphic
to `ℤⁿ`, written multiplicatively, by an isomorphism sending each generator to the
corresponding standard basis vector. Equivalently, any assignment of these basis vectors
into an abelian group extends uniquely to a group homomorphism.

Sources: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), Chapter 2,
Example 2.7(c) and Exercise 2-2, https://www.jmilne.org/math/CourseNotes/GT.pdf;
Clara Löh, *Geometric Group Theory*, Universität Regensburg, July 29, 2022,
Example 1.2.19 (rank two),
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted exists_mulEquiv_pi_int_of_commutator_relations (n : ℕ) :
    let rels : Set (FreeGroup (Fin n)) :=
      {w | ∃ i j : Fin n, i < j ∧ w = ⁅FreeGroup.of i, FreeGroup.of j⁆}
    (∃ e : PresentedGroup rels ≃* Multiplicative (Fin n → ℤ),
      ∀ i : Fin n, e (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
    ∀ (G : Type*) [CommGroup G] (f : Fin n → G),
      ∃! g : Multiplicative (Fin n → ℤ) →* G,
        ∀ i : Fin n, g (Multiplicative.ofAdd (Pi.single i 1)) = f i

end MathlibExt.GroupTheory.FreeAbelianPresentationWanted
