/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-!
# Saturated attribute sets for a union of dependencies

An attribute set is saturated under the union of two finite sets of functional dependencies
exactly when it is saturated under each set separately.

Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 8.12(a), p. 188.
-/

public section

namespace Cslib.Databases

variable {A : Type*} [DecidableEq A]

private theorem closureStep_eq_self_iff_rules (F : Finset (FD A)) (X : Finset A) :
    closureStep F X = X ↔ ∀ f ∈ F, f.lhs ⊆ X → f.rhs ⊆ X := by
  rw [closureStep, Finset.union_eq_left]
  constructor
  · intro h f hf hl a ha
    exact h (Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hl⟩, ha⟩)
  · intro h a ha
    obtain ⟨f, hf, hr⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hf
    exact h f hm hl hr

variable [Fintype A]

private theorem closureStep_eq_self_iff_attrClosure (F : Finset (FD A)) (X : Finset A) :
    closureStep F X = X ↔ attrClosure F X = X := by
  constructor
  · intro h
    change closureLoop F (Fintype.card A) X = X
    cases Fintype.card A with
    | zero => rfl
    | succ n => simp [closureLoop, h]
  · intro h
    calc
      closureStep F X = closureStep F (attrClosure F X) := congrArg (closureStep F) h.symm
      _ = attrClosure F X := closureStep_attrClosure F X
      _ = X := h

/-- **Saturated sets for a union of FD theories.** For finite FD sets $F$ and $H$ over a finite
attribute type, an attribute set $X$ is saturated under $F ∪ H$ if and only if it is saturated
under both $F$ and $H$. Here saturation means that attribute closure leaves $X$ unchanged.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 8.12(a), p. 188. -/
theorem attrClosure_union_eq_self_iff (F H : Finset (FD A)) (X : Finset A) :
    attrClosure (F ∪ H) X = X ↔ attrClosure F X = X ∧ attrClosure H X = X := by
  simp only [← closureStep_eq_self_iff_attrClosure, closureStep_eq_self_iff_rules]
  constructor
  · intro h
    exact ⟨fun f hf => h f (Finset.mem_union_left H hf),
      fun f hf => h f (Finset.mem_union_right F hf)⟩
  · rintro ⟨hF, hH⟩ f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hF f hf
    · exact hH f hf

end Cslib.Databases
