/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Spatiotemporal
import Mathlib.Topology.Order

/-! # Regression tests for topological temporal models -/

namespace Cslib.Modal.Spatiotemporal.Tests

private inductive Atom where
  | start | middlePoint | middleAll | finish | splitting

local instance : TopologicalSpace Bool := ⊤

private def model : Model Atom ℕ Bool where
  flow := Flow.ofLinearOrder ℕ
  nonemptySpace := ⟨false⟩
  valuation
    | .start, t => {_x | t = 0}
    | .middlePoint, t => {x | t = 1 ∧ x = false}
    | .middleAll, t => {_x | t = 1}
    | .finish, t => {_x | t = 2}
    | .splitting, t => {x | (t = 1 ∧ x = false) ∨ (t = 2 ∧ x = true)}

private def start : Term Atom := .atom .start
private def point : Term Atom := .atom .middlePoint
private def middle : Term Atom := .atom .middleAll
private def finish : Term Atom := .atom .finish
private def split : Term Atom := .atom .splitting

-- Until excludes the current point and the endpoint from the left obligation.
example : false ∈ model.region (.binary .until point finish) 0 := by
  change ∃ s : ℕ, 0 < s ∧ s = 2 ∧ ∀ i, 0 < i → i < s → i = 1 ∧ false = false
  exact ⟨2, by omega, rfl, fun i hi his => ⟨by omega, rfl⟩⟩

-- The same space point must satisfy the left guard; the other point cannot borrow it.
example : true ∉ model.region (.binary .until point finish) 0 := by
  change ¬ ∃ s : ℕ, 0 < s ∧ s = 2 ∧ ∀ i, 0 < i → i < s → i = 1 ∧ true = false
  rintro ⟨s, _, rfl, left⟩
  exact Bool.noConfusion (left 1 (by omega) (by omega)).2

-- A witness at the present time is not allowed.
example : false ∉ model.region (.binary .until middle finish) 2 := by
  change ¬ ∃ s : ℕ, 2 < s ∧ s = 2 ∧ ∀ i, 2 < i → i < s → i = 1
  rintro ⟨s, hs, rfl, _⟩
  omega

-- Since mirrors the direction and still excludes both endpoints from the guard.
example : false ∈ model.region (.binary .since point start) 2 := by
  change ∃ s : ℕ, s < 2 ∧ s = 0 ∧ ∀ i, s < i → i < 2 → i = 1 ∧ false = false
  exact ⟨0, by omega, rfl, fun i hi his => ⟨by omega, rfl⟩⟩

example : true ∉ model.region (.binary .since point start) 2 := by
  change ¬ ∃ s : ℕ, s < 2 ∧ s = 0 ∧ ∀ i, s < i → i < 2 → i = 1 ∧ true = false
  rintro ⟨s, _, rfl, left⟩
  exact Bool.noConfusion (left 1 (by omega) (by omega)).2

-- At zero there is no strict past, even if the right operand already holds.
example : false ∉ model.region (.binary .since point start) 0 := by
  change ¬ ∃ s : ℕ, s < 0 ∧ s = 0 ∧ ∀ i, s < i → i < 0 → i = 1 ∧ false = false
  rintro ⟨s, hs, _, _⟩
  omega

-- A temporal region can cover the space with different witnesses for its points.
example : model.satisfies (.everywhere (.unary .eventuallyFuture split)) 0 := by
  rw [Model.satisfies_everywhere_iff]
  intro x
  change ∃ s : ℕ, 0 < s ∧ ((s = 1 ∧ x = false) ∨ (s = 2 ∧ x = true))
  cases x
  · exact ⟨1, by omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨2, by omega, Or.inr ⟨rfl, rfl⟩⟩

-- Moving the spatially universal test inside the diamond requires a single global witness.
example : ¬ model.satisfies (.unary .eventuallyFuture (.everywhere split)) 0 := by
  change ¬ ∃ s : ℕ, 0 < s ∧ model.satisfies (.everywhere split) s
  rintro ⟨s, _, h⟩
  have all := (Model.satisfies_everywhere_iff _ _ _).mp h
  have hf := all false
  have ht := all true
  change (s = 1 ∧ false = false) ∨ (s = 2 ∧ false = true) at hf
  change (s = 1 ∧ true = false) ∨ (s = 2 ∧ true = true) at ht
  rcases hf with ⟨rfl, _⟩ | ⟨_, bad⟩
  · rcases ht with ⟨_, bad⟩ | ⟨bad, _⟩ <;> cases bad
  · cases bad

example : model.satisfies (.binary .until (.everywhere middle) (.everywhere finish)) 0 := by
  change ∃ s : ℕ, 0 < s ∧ model.satisfies (.everywhere finish) s ∧
    ∀ i, 0 < i → i < s → model.satisfies (.everywhere middle) i
  refine ⟨2, by omega, ?_, ?_⟩
  · rw [Model.satisfies_everywhere_iff]
    exact fun _ => rfl
  · intro i hi his
    rw [Model.satisfies_everywhere_iff]
    intro _
    change i = 1
    omega

example : ¬ model.satisfies (.binary .until (.everywhere point) (.everywhere finish)) 0 := by
  change ¬ ∃ s : ℕ, 0 < s ∧ model.satisfies (.everywhere finish) s ∧
    ∀ i, 0 < i → i < s → model.satisfies (.everywhere point) i
  rintro ⟨s, _, last, left⟩
  have hs : s = 2 := (Model.satisfies_everywhere_iff _ _ _).mp last false
  subst s
  have bad := (Model.satisfies_everywhere_iff _ _ _).mp (left 1 (by omega) (by omega)) true
  change 1 = 1 ∧ true = false at bad
  exact Bool.noConfusion bad.2

example : model.satisfies (.binary .since (.everywhere middle) (.everywhere start)) 2 := by
  change ∃ s : ℕ, s < 2 ∧ model.satisfies (.everywhere start) s ∧
    ∀ i, s < i → i < 2 → model.satisfies (.everywhere middle) i
  refine ⟨0, by omega, ?_, ?_⟩
  · rw [Model.satisfies_everywhere_iff]
    exact fun _ => rfl
  · intro i hsi hi
    rw [Model.satisfies_everywhere_iff]
    intro _
    change i = 1
    omega

example : true ∈ model.region (.unary .next finish) 1 := by
  change ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent 1 s ∧ s = 2
  exact ⟨2, (Flow.adjacent_nat_iff _ _).2 rfl, rfl⟩

example : true ∉ model.region (.unary .next finish) 0 := by
  change ¬ ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent 0 s ∧ s = 2
  rintro ⟨s, step, rfl⟩
  have := (Flow.adjacent_nat_iff _ _).1 step
  omega

example : true ∈ model.region (.unary .previous start) 1 := by
  change ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent s 1 ∧ s = 0
  exact ⟨0, (Flow.adjacent_nat_iff _ _).2 rfl, rfl⟩

example : true ∉ model.region (.unary .previous start) 2 := by
  change ¬ ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent s 2 ∧ s = 0
  rintro ⟨s, step, rfl⟩
  have := (Flow.adjacent_nat_iff _ _).1 step
  omega

-- Endpoint box vacuity and endpoint diamond failure.
example : model.satisfies (.unary .alwaysPast (.everywhere finish)) 0 := by
  change ∀ s : ℕ, s < 0 → _
  intro s hs
  omega

example : ¬ model.satisfies (.unary .eventuallyPast (.everywhere start)) 0 := by
  change ¬ ∃ s : ℕ, s < 0 ∧ _
  rintro ⟨s, hs, _⟩
  omega

example : model.satisfies (.unary .eventuallyPast (.everywhere start)) 1 := by
  change ∃ s : ℕ, s < 1 ∧ model.satisfies (.everywhere start) s
  refine ⟨0, by omega, ?_⟩
  rw [Model.satisfies_everywhere_iff]
  exact fun _ => rfl

example : model.satisfies (.unary .alwaysFuture (.neg (.everywhere finish))) 2 := by
  change ∀ s : ℕ, 2 < s → ¬ model.satisfies (.everywhere finish) s
  intro s hs h
  have h₂ : s = 2 := (Model.satisfies_everywhere_iff _ _ _).mp h true
  omega

example : ¬ model.satisfies (.unary .alwaysFuture (.neg (.everywhere finish))) 1 := by
  change ¬ ∀ s : ℕ, 1 < s → ¬ model.satisfies (.everywhere finish) s
  intro h
  refine h 2 (by omega) ?_
  rw [Model.satisfies_everywhere_iff]
  exact fun _ => rfl

-- Indiscrete interior does not leave this proper, nonempty set unchanged.
example : false ∉ model.region (.interior point) 1 := by
  change false ∉ interior (model.region point 1)
  intro h
  have hopen : @IsOpen Bool (⊤ : TopologicalSpace Bool) (interior (model.region point 1)) :=
    isOpen_interior
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with hzero | hfull
  · rw [hzero] at h
    exact h
  · have htrue : true ∈ interior (model.region point 1) := hfull.symm ▸ Set.mem_univ true
    have hfalse := interior_subset htrue
    change 1 = 1 ∧ true = false at hfalse
    exact Bool.noConfusion hfalse.2

example : true ∈ model.region (.inter (.compl point) middle) 1 := by
  change (¬ (1 = 1 ∧ true = false)) ∧ 1 = 1
  exact ⟨fun h => Bool.noConfusion h.2, rfl⟩

-- CSLib's inclusive until can hold at the witness now, unlike strict until.
example : model.satisfies (Formula.ofLTL start (.until (.atom middle) (.atom finish))) 2 := by
  apply (model.satisfies_ofLTL_until start (.atom middle) (.atom finish) 2).2
  left
  change model.satisfies (.everywhere finish) 2
  rw [Model.satisfies_everywhere_iff]
  exact fun _ => rfl

-- A later CSLib until witness also requires the left operand now.
example : ¬ model.satisfies (Formula.ofLTL start (.until (.atom middle) (.atom finish))) 0 := by
  intro h
  rcases (model.satisfies_ofLTL_until start (.atom middle) (.atom finish) 0).1 h with he | ⟨hm, _⟩
  · change model.satisfies (.everywhere finish) 0 at he
    have h₂ : 0 = 2 := (Model.satisfies_everywhere_iff _ _ _).mp he true
    omega
  · change model.satisfies (.everywhere middle) 0 at hm
    have h₁ : 0 = 1 := (Model.satisfies_everywhere_iff _ _ _).mp hm true
    omega

example : (.everywhere (.inter (.interior point) (.unary .next middle)) : Formula Atom)
    |>.InFragment .nextTerms := ⟨trivial, Or.inr rfl, trivial⟩

example : (.binary .since (.everywhere point) (.everywhere middle) : Formula Atom)
    |>.InFragment .nextTerms := ⟨rfl, trivial, trivial⟩

example : ¬ (.everywhere (.compl (.binary .until point middle)) : Formula Atom).InFragment
    .nextTerms := by
  rintro ⟨bad, _, _⟩
  cases bad

example : (.unary .alwaysPast (.everywhere (.unary .alwaysFuture point)) : Formula Atom)
    |>.InFragment .boxes := ⟨Or.inr rfl, Or.inl rfl, trivial⟩

example : ¬ (.unary .eventuallyFuture (.everywhere point) : Formula Atom).InFragment .boxes := by
  rintro ⟨bad | bad, _⟩ <;> cases bad

example : ¬ (.binary .until (.everywhere point) (.everywhere middle) : Formula Atom).InFragment
    .boxes := And.left

example : (.binary .until (.everywhere (.unary .next point)) (.everywhere finish) : Formula Atom)
    |>.InFragment .future := ⟨rfl, ⟨Or.inl rfl, trivial⟩, trivial⟩

example : ¬ (.everywhere (.unary .alwaysPast point) : Formula Atom).InFragment .future := by
  rintro ⟨bad | bad | bad, _⟩ <;> cases bad

example : (.unary .eventuallyFuture (.everywhere (.unary .alwaysFuture point)) : Formula Atom)
    |>.InFragment .futureBoxes := ⟨Or.inr rfl, Or.inl rfl, trivial⟩

example : ¬ (.everywhere (.unary .next point) : Formula Atom).InFragment .futureBoxes := by
  rintro ⟨bad | bad, _⟩ <;> cases bad

example : ¬ ((.neg (.conj (.everywhere finish) (.everywhere (.unary .previous point))) :
    Formula Atom).InFragment .future) := by
  rintro ⟨_, bad | bad | bad, _⟩ <;> cases bad

-- A flow can have infinitely many times without every model satisfying the finite-state assumption.
local instance : TopologicalSpace ℕ := ⊤

private def changing : Model Unit ℕ ℕ where
  flow := Flow.ofLinearOrder ℕ
  nonemptySpace := ⟨0⟩
  valuation _ t := {t}

example : ¬ changing.FiniteState := by
  intro h
  have hr := h (.atom ())
  change (Set.range (fun t : ℕ => ({t} : Set ℕ))).Finite at hr
  have hinj : Function.Injective (fun t : ℕ => ({t} : Set ℕ)) := by
    intro a b hab
    have hmem : a ∈ ({b} : Set ℕ) := by
      change ({a} : Set ℕ) = {b} at hab
      rw [← hab]
      exact Set.mem_singleton a
    exact Set.mem_singleton_iff.mp hmem
  exact Set.infinite_range_of_injective hinj hr

example (M : Model Atom (Fin 3) Bool) : M.FiniteState := M.finiteState_of_finite_time

-- At adjacent times, there is no intermediate guard at all, but the witness still uses the right
-- operand. These examples distinguish the roles even where the old examples were symmetric.
example : true ∈ model.region (.binary .since middle start) 1 := by
  change ∃ s : ℕ, s < 1 ∧ s = 0 ∧ ∀ i, s < i → i < 1 → i = 1
  exact ⟨0, by omega, rfl, fun i hi his => by omega⟩

example : true ∈ model.region (.binary .until start finish) 1 := by
  change ∃ s : ℕ, 1 < s ∧ s = 2 ∧ ∀ i, 1 < i → i < s → i = 0
  exact ⟨2, by omega, rfl, fun i hi his => by omega⟩

example : true ∉ model.region (.unary .eventuallyFuture finish) 2 := by
  change ¬ ∃ s : ℕ, 2 < s ∧ s = 2
  rintro ⟨s, hs, rfl⟩
  omega

example : true ∉ model.region (.unary .previous middle) 0 := by
  change ¬ ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent s 0 ∧ s = 1
  rintro ⟨s, ⟨hs, _⟩, _⟩
  exact Nat.not_lt_zero s hs

example : true ∉ (⟨Flow.ofLinearOrder (Fin 2), ⟨false⟩, fun _ _ => Set.univ⟩ :
    Model Atom (Fin 2) Bool).region (.unary .next start) 1 := by
  rintro ⟨s, ⟨hs, _⟩, _⟩
  have h₁ : (1 : ℕ) < s.val := hs
  have h₂ := s.isLt
  omega

example : ¬ (.everywhere (.unary .eventuallyFuture point) : Formula Atom).InFragment
    .nextTerms := by
  rintro ⟨bad | bad, _⟩ <;> cases bad

example : (.unary .alwaysPast (.everywhere point) : Formula Atom).InFragment .nextTerms :=
  ⟨Or.inl rfl, trivial⟩

example : ¬ (.binary .since (.everywhere point) (.everywhere middle) : Formula Atom).InFragment
    .future := by
  rintro ⟨bad, _⟩
  cases bad

example : ¬ (.binary .until (.everywhere point) (.everywhere middle) : Formula Atom).InFragment
    .futureBoxes := And.left

example : model.satisfies (Formula.ofLTL point .top) 0 := by
  change ¬ (¬ model.satisfies (.everywhere point) 0 ∧ ¬ ¬ model.satisfies (.everywhere point) 0)
  exact fun h => h.2 h.1

example : ¬ model.satisfies (Formula.ofLTL start (.next (.atom finish))) 0 := by
  change ¬ ∃ s : ℕ, (Flow.ofLinearOrder ℕ).Adjacent 0 s ∧ model.satisfies (.everywhere finish) s
  rintro ⟨s, step, h⟩
  have h₁ := (Flow.adjacent_nat_iff _ _).1 step
  have h₂ : s = 2 := (Model.satisfies_everywhere_iff _ _ _).mp h true
  omega

-- Nonemptiness rules out a formula that would hold vacuously on the empty space.
example : ¬ Satisfiable.{0, 0, 0}
    (.conj (.everywhere point) (.everywhere (.compl point)) : Formula Atom) := by
  rintro ⟨Time, Space, topology, M, t, h₁, h₂⟩
  obtain ⟨x⟩ := M.nonemptySpace
  have hx₁ : x ∈ M.region point t := by
    rw [show M.region point t = Set.univ from h₁]
    trivial
  have hx₂ : x ∈ M.region (.compl point) t := by
    rw [show M.region (.compl point) t = Set.univ from h₂]
    trivial
  exact hx₂ hx₁

example : Satisfiable.{0, 0, 0} (.conj (.everywhere start)
    (.unary .eventuallyFuture (.neg (.everywhere start))) : Formula Atom) := by
  refine ⟨ℕ, Bool, inferInstance, model, 0, ?_, 1, show (0 : ℕ) < 1 by omega, fun h => ?_⟩
  · rw [Model.satisfies_everywhere_iff]
    exact fun _ => rfl
  · have h₁ : 1 = 0 := (Model.satisfies_everywhere_iff _ _ _).mp h true
    omega

example : ¬ NatSatisfiable.{0, 0} (.neg (.unary .next (Formula.truth start)) : Formula Atom) := by
  rintro ⟨Space, topology, M, t, hflow, h⟩
  apply h
  change ∃ s, M.flow.Adjacent t s ∧ M.satisfies (Formula.truth start) s
  rw [hflow]
  exact ⟨t + 1, (Flow.adjacent_nat_iff _ _).2 rfl, fun h => h.2 h.1⟩

end Cslib.Modal.Spatiotemporal.Tests
