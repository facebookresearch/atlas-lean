/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyChase
import Mathlib.Data.List.Lex

/-!
# Tests for the functional-dependency chase

Both relations have three attributes. Variables are bit strings ordered lexicographically.
One case exercises a conflict after a single-column replacement, including its effect on
another relation. Another case checks composition, where reversing two replacements would give
a different image. The tests also distinguish a partial prefix and an empty successful instance
from failure.
-/

namespace Cslib.Databases.FDChaseTests

open FDChase

private abbrev schema : RelationalSchema where
  Name := Bool
  Attr _ := Fin 3

private abbrev Bits := List Bool
private abbrev Term := Bits ⊕ Bits
private abbrev Row := Fin 3 → Term
private abbrev Atoms := AtomSet schema Bits Bits

private def k : Term := .inl []
private def a : Term := .inl [false]
private def b : Term := .inl [true]
private def x : Bits := [false, true]
private def y : Bits := [true]

private def atoms (r q : Set Row) (hr : r.Finite) (hq : q.Finite) : Atoms :=
  ⟨fun name => if name then q else r, fun name => by cases name <;> assumption⟩

private def wide : FD (Fin 3) := ⟨{0}, {1, 2}⟩
private def narrow : FD (Fin 3) := ⟨{0}, {1}⟩

private def wideDeps : (R : schema.Name) → Set (FD (schema.Attr R)) :=
  fun R => if R then ∅ else {wide}

private def narrowDeps : (R : schema.Name) → Set (FD (schema.Attr R)) := fun _ => {narrow}

private def r₀ : Row := ![k, a, b]
private def r₁ : Row := ![k, .inr x, .inr x]
private def q₀ : Row := ![.inr x, b, a]
private def r₂ : Row := ![k, a, a]
private def q₁ : Row := ![a, b, a]

private def conflict : Atoms :=
  atoms {r₀, r₁} {q₀} ((Set.finite_singleton _).insert _) (Set.finite_singleton _)

private def afterFirst : Atoms :=
  atoms {r₀, r₂} {q₁} ((Set.finite_singleton _).insert _) (Set.finite_singleton _)

-- Separate columns demand different replacements of x. Selecting one column does not
-- apply the other replacement simultaneously.
example : replacementOf (r₀ 1) (r₁ 1) = some (x, a) ∧
    replacementOf (r₀ 2) (r₁ 2) = some (x, b) := by decide

example : replacementOf (r₀ 2) (r₂ 2) = none ∧ r₀ 2 ≠ r₂ 2 := by decide

-- Compute whole extents directly: substitution rewrites both occurrences in R and
-- the occurrence in Q, preserving the constants in every row.
private theorem conflict_image : mapTerms (replace (x, a)) conflict = afterFirst := by
  have hr₀ : replace (x, a) ∘ r₀ = r₀ := by decide
  have hr₁ : replace (x, a) ∘ r₁ = r₂ := by decide
  have hq₀ : replace (x, a) ∘ q₀ = q₁ := by decide
  apply Subtype.ext
  funext R
  cases R
  · change (fun t => replace (x, a) ∘ t) '' {r₀, r₁} = ({r₀, r₂} : Set Row)
    rw [Set.image_insert_eq, Set.image_singleton, hr₀, hr₁]
  · change (fun t => replace (x, a) ∘ t) '' {q₀} = ({q₁} : Set Row)
    rw [Set.image_singleton, hq₀]

private theorem wide_step (i : Fin 3) (hi : i ∈ wide.rhs) :
    Step wideDeps conflict (replacementOf (r₀ i) (r₁ i)) := by
  refine ⟨false, wide, rfl, i, hi, r₀, .inl rfl, r₁, .inr rfl, ?_, ?_, rfl⟩
  · intro j hj
    have h : j = 0 := Finset.mem_singleton.mp hj
    subst j
    rfl
  · have h : i = 1 ∨ i = 2 := by simpa [wide] using hi
    rcases h with rfl | rfl <;> decide

example : Step wideDeps conflict (some (x, b)) := wide_step 2 (by decide)

private theorem first_step : Step wideDeps conflict (some (x, a)) := wide_step 1 (by decide)

private theorem failing_step : Step wideDeps afterFirst none := by
  refine ⟨false, wide, rfl, (2 : Fin 3), by decide, r₀, .inl rfl, r₂, .inr rfl, ?_, by decide, rfl⟩
  intro j hj
  have h : j = 0 := Finset.mem_singleton.mp hj
  subst j
  rfl

example : ∃ s : Sequence wideDeps conflict, s.outcome = none := by
  refine ⟨⟨[(x, a)], none, ?_, by simp⟩, rfl⟩
  refine .next first_step ?_
  rw [conflict_image]
  exact .fail failing_step

private def s₀ : Row := ![k, .inr x, a]
private def s₁ : Row := ![k, .inr y, a]
private def t₀ : Row := ![.inr x, .inr x, k]
private def t₁ : Row := ![.inr x, a, k]
private def s₂ : Row := ![k, a, a]
private def t₂ : Row := ![a, a, k]

private def initial : Atoms :=
  atoms {s₀, s₁} {t₀, t₁} ((Set.finite_singleton _).insert _) ((Set.finite_singleton _).insert _)

private def middle : Atoms :=
  atoms {s₀} {t₀, t₁} (Set.finite_singleton _) ((Set.finite_singleton _).insert _)

private def final : Atoms := atoms {s₂} {t₂} (Set.finite_singleton _) (Set.finite_singleton _)

-- Lexicographic order looks at the first unequal bit, not the length of the string.
example : x < y ∧ replacementOf (s₁ 1) (s₀ 1) = some (y, .inr x) := by decide

-- The prefix with no replacements is a run but not a completed chase: these two
-- rows agree on the key and disagree on the dependent column.
example : Run narrowDeps initial [] (some initial) := .nil initial

example : ¬ narrow.HoldsIn (initial.val false) := by
  intro h
  have heq := h s₀ (.inl rfl) s₁ (.inr rfl) (fun i hi => by
    have hi' : i = 0 := Finset.mem_singleton.mp hi
    subst i
    rfl) (1 : Fin 3) (by decide)
  exact (by decide : s₀ 1 ≠ s₁ 1) heq

private theorem initial_step : Step narrowDeps initial (some (y, .inr x)) := by
  refine ⟨false, narrow, rfl, (1 : Fin 3), by decide, s₀, .inl rfl, s₁, .inr rfl, ?_, by decide, ?_⟩
  · intro j hj
    have h : j = 0 := Finset.mem_singleton.mp hj
    subst j
    rfl
  · decide

private theorem middle_step : Step narrowDeps middle (some (x, a)) := by
  refine ⟨true, narrow, rfl, (1 : Fin 3), by decide, t₀, .inl rfl, t₁, .inr rfl, ?_, by decide, rfl⟩
  intro j hj
  have h : j = 0 := Finset.mem_singleton.mp hj
  subst j
  rfl

private theorem initial_image : mapTerms (replace (y, .inr x)) initial = middle := by
  have hs₀ : replace (y, .inr x) ∘ s₀ = s₀ := by decide
  have hs₁ : replace (y, .inr x) ∘ s₁ = s₀ := by decide
  have ht₀ : replace (y, .inr x) ∘ t₀ = t₀ := by decide
  have ht₁ : replace (y, .inr x) ∘ t₁ = t₁ := by decide
  apply Subtype.ext
  funext R
  cases R
  · change (fun t => replace (y, .inr x) ∘ t) '' {s₀, s₁} = ({s₀} : Set Row)
    simp only [Set.image_insert_eq, Set.image_singleton, hs₀, hs₁, Set.insert_eq_of_mem,
      Set.mem_singleton_iff]
  · change (fun t => replace (y, .inr x) ∘ t) '' {t₀, t₁} = ({t₀, t₁} : Set Row)
    rw [Set.image_insert_eq, Set.image_singleton, ht₀, ht₁]

private theorem middle_image : mapTerms (replace (x, a)) middle = final := by
  have hs₀ : replace (x, a) ∘ s₀ = s₂ := by decide
  have ht₀ : replace (x, a) ∘ t₀ = t₂ := by decide
  have ht₁ : replace (x, a) ∘ t₁ = t₂ := by decide
  apply Subtype.ext
  funext R
  cases R
  · change (fun t => replace (x, a) ∘ t) '' {s₀} = ({s₂} : Set Row)
    rw [Set.image_singleton, hs₀]
  · change (fun t => replace (x, a) ∘ t) '' {t₀, t₁} = ({t₂} : Set Row)
    simp only [Set.image_insert_eq, Set.image_singleton, ht₀, ht₁, Set.insert_eq_of_mem,
      Set.mem_singleton_iff]

private theorem final_saturated : ¬ ∃ p, Step narrowDeps final p := by
  rintro ⟨_, R, _, _, i, _, u, hu, v, hv, _, hne, _⟩
  cases R
  · exact hne (congrFun ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) i)
  · exact hne (congrFun ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) i)

private def successful : Sequence narrowDeps initial where
  replacements := [(y, .inr x), (x, a)]
  outcome := some final
  run := by
    refine .next initial_step ?_
    rw [initial_image]
    refine .next middle_step ?_
    rw [middle_image]
    exact .nil final
  saturated := by
    rintro _ ⟨⟩
    exact final_saturated

-- Compute the composition on a term whose image would differ in the reverse order.
example : successful.hom rfl (.inr y) = a ∧
    replace (y, .inr x) (replace (x, a) (.inr y)) ≠ a := by decide

-- Client: apply the public image theorem to the successful run above.
example : mapTerms (successful.hom rfl) initial = final := successful.map_hom rfl

private def emptyAtoms : Atoms := atoms ∅ ∅ Set.finite_empty Set.finite_empty

private theorem empty_saturated : ¬ ∃ p, Step narrowDeps emptyAtoms p := by
  rintro ⟨_, R, _, _, _, _, _, h, _⟩
  cases R <;> exact h

private def emptySequence : Sequence narrowDeps emptyAtoms :=
  ⟨[], some emptyAtoms, .nil _, by rintro _ ⟨⟩; exact empty_saturated⟩

-- Failure is not the result on empty input, and no positive-length run can start there.
private theorem empty_unique : ∃! outcome, ∃ s : Sequence narrowDeps emptyAtoms,
    s.outcome = outcome := by
  refine ⟨some emptyAtoms, ⟨emptySequence, rfl⟩, ?_⟩
  rintro _ ⟨⟨_, _, run, _⟩, rfl⟩
  cases run with
  | nil => rfl
  | fail h => exact (empty_saturated ⟨_, h⟩).elim
  | next h _ => exact (empty_saturated ⟨_, h⟩).elim

example : result empty_unique = some emptyAtoms := by
  obtain ⟨_, h⟩ := Classical.choose_spec empty_unique
  exact (h _ ⟨emptySequence, rfl⟩).symm

example (replacements : ℕ → Bits × Term) :
    ¬ InfiniteRun narrowDeps emptyAtoms (fun _ => emptyAtoms) replacements :=
  fun h => empty_saturated ⟨_, (h.2 0).1⟩

-- An empty right side supplies no step, even with two distinct rows at the same key.
private def emptyRhs : (R : schema.Name) → Set (FD (schema.Attr R)) :=
  fun _ => {⟨{0}, ∅⟩}

example : ¬ ∃ p, Step emptyRhs initial p := by
  rintro ⟨_, R, f, hf, i, hi, _⟩
  have h : f = ⟨{0}, ∅⟩ := hf
  subst f
  exact Finset.notMem_empty i hi

end Cslib.Databases.FDChaseTests
