/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Mathlib.Data.Finset.Basic

/-! # Inductiveness of a Houdini candidate conjunction -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis.Houdini

variable {Name Store : Type*} {C : Finset Name}

/-- The candidate conjunction $J_A$ of an active subset $A$ of the finite set of candidate names
$C$ consists of the stores that satisfy $p_i$ for every name $i$ in $A$. Membership is by name, so
separate names may have the same interpretation. No active candidates means every store satisfies
$J_A$.

Source: I. Dillig, *Invariant Inference: Part II*, UT Austin CS 389L, slides 6–9,
<https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf>. -/
def candidateConjunction (p : C → Set Store) (A : Finset C) : Set Store :=
  {s | ∀ i ∈ A, s ∈ p i}

/-- **Inductiveness of a candidate conjunction.** The conjunction of the active names in `A` is
inductive from the entry set `I` if it is inductive for the loop-head transition that takes a
normally completed body step `T s t` only when the guard holds at the source `s`. The transition
uses a single label. Inductiveness here does not assert termination or absence of body faults.

Source: I. Dillig, *Invariant Inference: Part II*, UT Austin CS 389L, slides 6–9,
<https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf>. The loop-head relation and
normal-completion convention are made explicit here. -/
def IsInductiveConjunction (p : C → Set Store) (A : Finset C)
    (I G : Set Store) (T : Store → Store → Prop) : Prop :=
  let loopHead : LTS Store Unit := ⟨fun s _ t => s ∈ G ∧ T s t⟩
  loopHead.InductiveFrom I (candidateConjunction p A)

/-- The conjunction of the empty set of candidate names contains every store (derived here). -/
@[simp] theorem candidateConjunction_empty (p : C → Set Store) :
    candidateConjunction p ∅ = Set.univ := by
  ext s
  simp [candidateConjunction]

/-- The two obligations for an inductive candidate conjunction are initiation from every entry
store, and preservation from a store satisfying the *whole* active conjunction and the guard
along any normally completed body step.

Source: I. Dillig, *Invariant Inference: Part II*, UT Austin CS 389L, slides 6–9,
<https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf>. The equivalence to the transition system
formulation is derived here. -/
theorem isInductiveConjunction_iff (p : C → Set Store) (A : Finset C)
    (I G : Set Store) (T : Store → Store → Prop) :
    IsInductiveConjunction p A I G T ↔
      (∀ s ∈ I, s ∈ candidateConjunction p A) ∧
      (∀ s t, s ∈ candidateConjunction p A ∧ s ∈ G ∧ T s t → t ∈ candidateConjunction p A) := by
  change (I ⊆ candidateConjunction p A ∧
    (∀ s, ∀ _ : Unit, ∀ t, (s ∈ G ∧ T s t) →
      s ∈ candidateConjunction p A → t ∈ candidateConjunction p A)) ↔ _
  constructor
  · rintro ⟨hinit, hstep⟩
    exact ⟨fun _ hs => hinit hs, fun s t ⟨hs, hg, hst⟩ => hstep s () t ⟨hg, hst⟩ hs⟩
  · rintro ⟨hinit, hstep⟩
    exact ⟨fun _ hs => hinit _ hs, fun s _ t ⟨hg, hst⟩ hs => hstep s t ⟨hs, hg, hst⟩⟩

end Cslib.StaticAnalysis.Houdini
