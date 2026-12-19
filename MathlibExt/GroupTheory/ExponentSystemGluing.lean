/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack

/-!
# Gluing witnesses for exponent systems

To solve the concatenation of two systems of exponent equations, it suffices to solve each
system with assignments that agree on the names used by both. A glued assignment preserves
the values on every name used by either system. In particular, systems with disjoint sets
of used names can be solved independently even if they use the same type of names.
-/

@[expose] public section

namespace GroupKnapsack

variable {G ι : Type*}

/-- Collect the names of all powered factors in occurrence order, retaining repetitions. -/
def exponentSystemNames (es : List (List (ExponentFactor G ι))) : List ι :=
  es.flatMap fun e => e.filterMap fun
    | .const _ => none
    | .pow _ i => some i

/-- A name appears in the list exactly when some powered factor uses it. -/
theorem mem_exponentSystemNames_iff (es : List (List (ExponentFactor G ι))) (i : ι) :
    i ∈ exponentSystemNames es ↔ ∃ e ∈ es, ∃ g : G, ExponentFactor.pow g i ∈ e := by
  simp only [exponentSystemNames, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, f, hf, hi⟩
    cases f with
    | const g => cases hi
    | pow g j => exact ⟨e, he, g, Option.some.inj hi ▸ hf⟩
  · rintro ⟨e, he, g, hg⟩
    exact ⟨e, he, .pow g i, hg, rfl⟩

variable [Group G]

/-- An assignment witnesses the system if it makes every ordered product equal to one. -/
def IsExponentSystemWitness (es : List (List (ExponentFactor G ι))) (x : ι → ℕ) : Prop :=
  ∀ e ∈ es, (e.map (ExponentFactor.eval x)).prod = 1

/-- Agreement on the actual names preserves satisfaction; unused entries are irrelevant. -/
theorem IsExponentSystemWitness.of_agree {es : List (List (ExponentFactor G ι))} {x y : ι → ℕ}
    (hx : IsExponentSystemWitness es x) (agree : ∀ i ∈ exponentSystemNames es, x i = y i) :
    IsExponentSystemWitness es y := by
  intro e he
  have factors : e.map (ExponentFactor.eval x) = e.map (ExponentFactor.eval y) := by
    apply List.map_congr_left
    intro f hf
    cases f with
    | const g => rfl
    | pow g i =>
      exact congrArg (fun n : ℕ => g ^ n) (agree i ((mem_exponentSystemNames_iff es i).2
        ⟨e, he, g, hf⟩))
  exact (congrArg List.prod factors).symm.trans (hx e he)

/-- Compatible witnesses glue, retaining both assignments on their respective used names. -/
theorem IsExponentSystemWitness.glue {left right : List (List (ExponentFactor G ι))}
    {x y : ι → ℕ} (hx : IsExponentSystemWitness left x) (hy : IsExponentSystemWitness right y)
    (agree : ∀ i ∈ exponentSystemNames left, i ∈ exponentSystemNames right → x i = y i) :
    ∃ z : ι → ℕ, IsExponentSystemWitness (left ++ right) z ∧
      (∀ i ∈ exponentSystemNames left, z i = x i) ∧
      ∀ i ∈ exponentSystemNames right, z i = y i := by
  classical
  let z (i : ι) := if i ∈ exponentSystemNames left then x i else y i
  have leftEq (i : ι) (hi : i ∈ exponentSystemNames left) : z i = x i := by simp [z, hi]
  have rightEq (i : ι) (hi : i ∈ exponentSystemNames right) : z i = y i := by
    by_cases hl : i ∈ exponentSystemNames left
    · exact (leftEq i hl).trans (agree i hl hi)
    · simp [z, hl]
  refine ⟨z, ?_, leftEq, rightEq⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact (hx.of_agree fun i hi => (leftEq i hi).symm) e h
  · exact (hy.of_agree fun i hi => (rightEq i hi).symm) e h

/-- The combined system is solvable exactly when there are compatible local witnesses. -/
theorem exponentSystemSolvable_append_iff
    (left right : List (List (ExponentFactor G ι))) :
    ExponentSystemSolvable (left ++ right) ↔ ∃ x y : ι → ℕ,
      IsExponentSystemWitness left x ∧ IsExponentSystemWitness right y ∧
        ∀ i ∈ exponentSystemNames left, i ∈ exponentSystemNames right → x i = y i := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, z, fun e h => hz e (List.mem_append_left _ h),
      fun e h => hz e (List.mem_append_right _ h), fun _ _ _ => rfl⟩
  · rintro ⟨x, y, hx, hy, agree⟩
    obtain ⟨z, hz, _, _⟩ := hx.glue hy agree
    exact ⟨z, hz⟩

/-- With no shared used names, the two systems are solvable together if and only if each
is solvable separately. No separation of unused names or finiteness of the name type is needed. -/
theorem exponentSystemSolvable_append_iff_of_disjoint
    (left right : List (List (ExponentFactor G ι)))
    (disjoint : ∀ i ∈ exponentSystemNames left, i ∉ exponentSystemNames right) :
    ExponentSystemSolvable (left ++ right) ↔
      ExponentSystemSolvable left ∧ ExponentSystemSolvable right := by
  rw [exponentSystemSolvable_append_iff]
  constructor
  · rintro ⟨x, y, hx, hy, _⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨x, y, hx, hy, fun i hl hr => (disjoint i hl hr).elim⟩

end GroupKnapsack
