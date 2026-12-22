/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-! # Propositional semantics of functional dependencies

* `FD.TruthHolds` interprets an FD as an implication between conjunctions of Boolean variables.
* `FD.holdsIn_booleanPair_iff` relates a Boolean assignment to a relation of at most two rows.
* `entails_iff_forall_truthHolds` characterizes relational entailment by Boolean assignments.
-/

@[expose] public section

namespace Cslib.Databases

variable {A : Type*}

/-- **Propositional satisfaction of an FD.** If the assignment is true on every attribute of
its left side, it must be true on every attribute of its right side. -/
def FD.TruthHolds (f : FD A) (v : A → Bool) : Prop :=
  (∀ a ∈ f.lhs, v a = true) → ∀ a ∈ f.rhs, v a = true

/-- **The Boolean pair for an assignment.** An FD holds in the set containing the all-true row
and the assignment row if and only if the assignment propositionally satisfies the FD. -/
theorem FD.holdsIn_booleanPair_iff (f : FD A) (v : A → Bool) :
    f.HoldsIn ({(fun _ => true), v} : Set (A → Bool)) ↔ f.TruthHolds v := by
  constructor
  · intro h hleft a ha
    exact (h (fun _ => true) (Set.mem_insert_iff.mpr (Or.inl rfl))
      v (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl)))
      (fun i hi => (hleft i hi).symm) a ha).symm
  · intro h t ht u hu hleft a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hu
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · rfl
    · exact (h (fun i hi => (hleft i hi).symm) a ha).symm
    · exact h hleft a ha
    · rfl

/-- **Relational and propositional entailment coincide for FDs.** A finite set of functional
dependencies entails an FD if and only if every Boolean assignment that propositionally
satisfies the set also propositionally satisfies the FD.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 8.22, p. 189,
for the FD-only case. -/
theorem entails_iff_forall_truthHolds (F : Finset (FD A)) (f : FD A) :
    Entails F f ↔ ∀ v : A → Bool, (∀ g ∈ F, g.TruthHolds v) → f.TruthHolds v := by
  constructor
  · intro h v hv
    exact (f.holdsIn_booleanPair_iff v).mp
      (h Bool _ (fun g hg => (g.holdsIn_booleanPair_iff v).mpr (hv g hg)))
  · intro h V r hr t ht u hu hleft a ha
    classical
    let v : A → Bool := fun i => decide (t i = u i)
    have hv (g : FD A) (hg : g ∈ F) : g.TruthHolds v := by
      intro hgleft i hi
      exact decide_eq_true
        (hr g hg t ht u hu (fun j hj => of_decide_eq_true (hgleft j hj)) i hi)
    have hvleft : ∀ i ∈ f.lhs, v i = true := fun i hi => decide_eq_true (hleft i hi)
    exact of_decide_eq_true (h v hv hvleft a ha)

end Cslib.Databases
