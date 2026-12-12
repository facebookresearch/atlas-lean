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
from failure. A termination case checks on the rows themselves that the replaced variable leaves
the active domain, and applies the termination theorem. Expected rows and outcomes are specified
independently of the chase functions.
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

private def atoms (r q : Set Row) (hr : r.Finite) (hq : q.Finite) : Atoms where
  val name := if name then q else r
  property := by
    apply (RelationalSchema.Instance.isFinite_iff_finite_tagged_rows (S := schema) _).2
    exact Set.finite_iUnion fun name => by
      cases name
      · exact hr.image _
      · exact hq.image _

private def wide : FD (Fin 3) := ⟨{0}, {1, 2}⟩
private def narrow : FD (Fin 3) := ⟨{0}, {1}⟩

private def wideDeps : (R : schema.Name) → Set (FD (schema.Attr R)) :=
  fun R => if R then ∅ else {wide}

private def narrowDeps : (R : schema.Name) → Set (FD (schema.Attr R)) := fun _ => {narrow}

private theorem agree_on_key {u v : Row} (h : u 0 = v 0) :
    ∀ j ∈ ({0} : Finset (Fin 3)), u j = v j := by
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  exact h

private theorem row_eq {u v : Row} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) (h₂ : u 2 = v 2) :
    u = v := by
  funext i
  have h : ∀ j, u j = v j := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨h₀, h₁, h₂⟩
  exact h i

private theorem replace_hits (z : Bits) (t : Term) : replace (z, t) (.inr z) = t := by
  rw [replace_inr, ite_eq_left rfl]

private theorem replace_misses {x₁ x₂ : Bits} (h : x₁ ≠ x₂) (t : Term) :
    replace (x₂, t) (.inr x₁) = .inr x₁ := by
  rw [replace_inr, ite_eq_right h]

private def r₀ : Row := ![k, a, b]
private def r₁ : Row := ![k, .inr x, .inr x]
private def q₀ : Row := ![.inr x, b, a]
private def r₂ : Row := ![k, a, a]
private def q₁ : Row := ![a, b, a]

private def conflict : Atoms :=
  atoms {r₀, r₁} {q₀} ((Set.finite_singleton _).insert _) (Set.finite_singleton _)

private def afterFirst : Atoms :=
  atoms {r₀, r₂} {q₁} ((Set.finite_singleton _).insert _) (Set.finite_singleton _)

-- The same row in two different relations contributes two differently tagged atoms.
example : (⋃ R, Sigma.mk (β := fun _ : Bool => Row) R ''
    (atoms {r₀} {r₀} (Set.finite_singleton _) (Set.finite_singleton _)).val R) =
    {⟨false, r₀⟩, ⟨true, r₀⟩} := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨R, t, ht, rfl⟩
    cases R
    · exact Or.inl (congrArg (Sigma.mk false) ht)
    · exact Or.inr (congrArg (Sigma.mk true) ht)
  · rintro (rfl | rfl)
    · exact ⟨false, r₀, rfl, rfl⟩
    · exact ⟨true, r₀, rfl, rfl⟩

-- Separate columns demand different replacements of x. Selecting one does not apply both.
private theorem action_first : replacementOf (r₀ 1) (r₁ 1) = some (x, a) :=
  replacementOf_inl_inr [false] x

private theorem action_second : replacementOf (r₀ 2) (r₁ 2) = some (x, b) :=
  replacementOf_inl_inr [true] x

private theorem action_conflict : replacementOf (r₀ 2) (r₂ 2) = none :=
  replacementOf_inl_inl [true] [false]

-- Compute whole extents through the public image law and compare exact rows:
-- the two occurrences in R and the occurrence in Q must all be rewritten.
private theorem conflict_image : mapTerms (replace (x, a)) conflict = afterFirst := by
  have hr₀ : replace (x, a) ∘ r₀ = r₀ :=
    row_eq (replace_inl _ _) (replace_inl _ _) (replace_inl _ _)
  have hr₁ : replace (x, a) ∘ r₁ = r₂ :=
    row_eq (replace_inl _ _) (replace_hits _ _) (replace_hits _ _)
  have hq₀ : replace (x, a) ∘ q₀ = q₁ :=
    row_eq (replace_hits _ _) (replace_inl _ _) (replace_inl _ _)
  apply AtomSet.ext
  funext R
  rw [mapTerms_val]
  cases R
  · change (fun t => replace (x, a) ∘ t) '' {r₀, r₁} = ({r₀, r₂} : Set Row)
    rw [Set.image_insert_eq, Set.image_singleton, hr₀, hr₁]
  · change (fun t => replace (x, a) ∘ t) '' {q₀} = ({q₁} : Set Row)
    rw [Set.image_singleton, hq₀]

private theorem wide_step (i : Fin 3) (hi : i ∈ wide.rhs) :
    Step wideDeps conflict (replacementOf (r₀ i) (r₁ i)) := by
  refine step_iff.mpr ⟨false, wide, rfl, i, hi, r₀, .inl rfl, r₁, .inr rfl,
    agree_on_key rfl, ?_, rfl⟩
  have h : i = 1 ∨ i = 2 := by simpa [wide] using hi
  rcases h with rfl | rfl <;> decide

example : Step wideDeps conflict (some (x, b)) := action_second ▸ wide_step 2 (by decide)

private theorem first_step : Step wideDeps conflict (some (x, a)) :=
  action_first ▸ wide_step 1 (by decide)

private theorem failing_step : Step wideDeps afterFirst none := by
  refine step_iff.mpr ⟨false, wide, rfl, (2 : Fin 3), by decide, r₀, .inl rfl, r₂, .inr rfl,
    agree_on_key rfl, by decide, action_conflict.symm⟩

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

-- The first unequal bit, not length, decides which variable to keep.
private theorem x_lt_y : x < y := by decide

example : replacementOf (s₁ 1) (s₀ 1) = some (y, .inr x) := by
  change replacementOf (.inr y : Term) (.inr x) = _
  rw [replacementOf_inr_inr, max_eq_left x_lt_y.le, min_eq_right x_lt_y.le]

-- The prefix with no replacements is a run but not a completed chase: these two
-- rows agree on the key and disagree on the dependent column.
example : Run narrowDeps initial [] (some initial) := .nil initial

example : ¬ narrow.HoldsIn (initial.val false) := by
  intro h
  exact (narrow.holdsIn_iff_not_exists_violation (initial.val false)).mp h
    ⟨s₀, .inl rfl, s₁, .inr rfl, (1 : Fin 3), by decide, agree_on_key rfl, by decide⟩

private theorem initial_step : Step narrowDeps initial (some (y, .inr x)) := by
  refine step_iff.mpr ⟨false, narrow, rfl, (1 : Fin 3), by decide, s₀, .inl rfl, s₁, .inr rfl,
    agree_on_key rfl, by decide, ?_⟩
  change some (y, .inr x) = replacementOf (.inr x : Term) (.inr y)
  rw [replacementOf_inr_inr, max_eq_right x_lt_y.le, min_eq_left x_lt_y.le]

private theorem middle_step : Step narrowDeps middle (some (x, a)) :=
  step_iff.mpr ⟨true, narrow, rfl, (1 : Fin 3), by decide, t₀, .inl rfl, t₁, .inr rfl,
    agree_on_key rfl, by decide, (replacementOf_inr_inl x [false]).symm⟩

private theorem initial_image : mapTerms (replace (y, .inr x)) initial = middle := by
  have hxy : x ≠ y := ne_of_lt x_lt_y
  have hs₀ : replace (y, (.inr x : Term)) ∘ s₀ = s₀ :=
    row_eq (replace_inl _ _) (replace_misses hxy _) (replace_inl _ _)
  have hs₁ : replace (y, (.inr x : Term)) ∘ s₁ = s₀ :=
    row_eq (replace_inl _ _) (replace_hits _ _) (replace_inl _ _)
  have ht₀ : replace (y, (.inr x : Term)) ∘ t₀ = t₀ :=
    row_eq (replace_misses hxy _) (replace_misses hxy _) (replace_inl _ _)
  have ht₁ : replace (y, (.inr x : Term)) ∘ t₁ = t₁ :=
    row_eq (replace_misses hxy _) (replace_inl _ _) (replace_inl _ _)
  apply AtomSet.ext
  funext R
  rw [mapTerms_val]
  cases R
  · change (fun t => replace (y, .inr x) ∘ t) '' {s₀, s₁} = ({s₀} : Set Row)
    simp only [Set.image_insert_eq, Set.image_singleton, hs₀, hs₁, Set.insert_eq_of_mem,
      Set.mem_singleton_iff]
  · change (fun t => replace (y, .inr x) ∘ t) '' {t₀, t₁} = ({t₀, t₁} : Set Row)
    rw [Set.image_insert_eq, Set.image_singleton, ht₀, ht₁]

private theorem middle_image : mapTerms (replace (x, a)) middle = final := by
  have hs₀ : replace (x, a) ∘ s₀ = s₂ :=
    row_eq (replace_inl _ _) (replace_hits _ _) (replace_inl _ _)
  have ht₀ : replace (x, a) ∘ t₀ = t₂ :=
    row_eq (replace_hits _ _) (replace_hits _ _) (replace_inl _ _)
  have ht₁ : replace (x, a) ∘ t₁ = t₂ :=
    row_eq (replace_hits _ _) (replace_inl _ _) (replace_inl _ _)
  apply AtomSet.ext
  funext R
  rw [mapTerms_val]
  cases R
  · change (fun t => replace (x, a) ∘ t) '' {s₀} = ({s₂} : Set Row)
    rw [Set.image_singleton, hs₀]
  · change (fun t => replace (x, a) ∘ t) '' {t₀, t₁} = ({t₂} : Set Row)
    simp only [Set.image_insert_eq, Set.image_singleton, ht₀, ht₁, Set.insert_eq_of_mem,
      Set.mem_singleton_iff]

private theorem final_saturated : ¬ ∃ p, Step narrowDeps final p := by
  rintro ⟨p, hp⟩
  obtain ⟨R, _, _, i, _, u, hu, v, hv, _, hne, _⟩ := step_iff.mp hp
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

private theorem successful_outcome : successful.outcome = some final := rfl

-- The forward order sends y through x to a; in the opposite order it ends at x.
example : successful.hom successful_outcome (.inr y) = a := by
  rw [Sequence.hom_apply]
  change replace (x, a) (replace (y, .inr x) (.inr y)) = a
  rw [replace_hits, replace_hits]

example : replace (y, .inr x) (replace (x, a) (.inr y)) ≠ a := by
  rw [replace_misses (ne_of_gt x_lt_y), replace_hits]
  decide

-- Client: apply the public image theorem to the successful run above.
example : mapTerms (successful.hom successful_outcome) initial = final :=
  successful.map_hom successful_outcome

private def emptyAtoms : Atoms := atoms ∅ ∅ Set.finite_empty Set.finite_empty

private theorem empty_saturated : ¬ ∃ p, Step narrowDeps emptyAtoms p := by
  rintro ⟨p, hp⟩
  obtain ⟨R, _, _, _, _, _, h, _⟩ := step_iff.mp hp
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

example : result empty_unique = some emptyAtoms := result_eq_outcome empty_unique emptySequence

example (replacements : ℕ → Bits × Term) :
    ¬ InfiniteRun narrowDeps emptyAtoms (fun _ => emptyAtoms) replacements :=
  fun h => empty_saturated ⟨_, h.step 0⟩

-- An empty right side supplies no step, even with two distinct rows at the same key.
private def emptyRhs : (R : schema.Name) → Set (FD (schema.Attr R)) :=
  fun _ => {⟨{0}, ∅⟩}

example : ¬ ∃ p, Step emptyRhs initial p := by
  rintro ⟨p, hp⟩
  obtain ⟨R, f, hf, i, hi, _⟩ := step_iff.mp hp
  have h : f = ⟨{0}, ∅⟩ := hf
  subst f
  exact Finset.notMem_empty i hi

-- Termination: the replaced variable y occurs in `initial` and, checked on the rows
-- themselves, in no row of `middle`, so the first step shrinks the active domain.
private theorem y_mem_initial :
    (.inr y : Term) ∈ RelationalSchema.Instance.activeDomain (S := schema) initial.val :=
  Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion₂.mpr ⟨s₁, .inr rfl, 1, rfl⟩⟩

private theorem y_not_mem_middle :
    (.inr y : Term) ∉ RelationalSchema.Instance.activeDomain (S := schema) middle.val := by
  intro h
  obtain ⟨R, h⟩ := Set.mem_iUnion.mp h
  obtain ⟨t, ht, i, hi⟩ := Set.mem_iUnion₂.mp h
  cases R
  · change t ∈ ({s₀} : Set Row) at ht
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (by decide : ∀ i : Fin 3, s₀ i ≠ .inr y) i hi
  · change t ∈ ({t₀, t₁} : Set Row) at ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact (by decide : ∀ i : Fin 3, t₀ i ≠ .inr y) i hi
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      exact (by decide : ∀ i : Fin 3, t₁ i ≠ .inr y) i hi

-- Client: the public shrinking theorem on the first step, matched against the direct check.
example : RelationalSchema.Instance.activeDomain (S := schema) middle.val ⊂
    RelationalSchema.Instance.activeDomain (S := schema) initial.val := by
  rw [← initial_image]
  exact initial_step.activeDomain_ssubset

example : ¬ RelationalSchema.Instance.activeDomain (S := schema) initial.val ⊆
    RelationalSchema.Instance.activeDomain (S := schema) middle.val :=
  fun h => y_not_mem_middle (h y_mem_initial)

-- Client: no infinite run exists from `initial`, where a non-failing step applies, nor from
-- `conflict`, whose completed sequence fails.
example (states : ℕ → Atoms) (replacements : ℕ → Bits × Term) :
    ¬ InfiniteRun narrowDeps initial states replacements :=
  not_infiniteRun states replacements

example (states : ℕ → Atoms) (replacements : ℕ → Bits × Term) :
    ¬ InfiniteRun wideDeps conflict states replacements :=
  not_infiniteRun states replacements

-- Repeating the applicable first step without moving to its image is not a run.
example : ¬ InfiniteRun narrowDeps initial (fun _ => initial) (fun _ => (y, .inr x)) := by
  rintro ⟨-, h⟩
  have h₀ := (h 0).2
  rw [initial_image] at h₀
  exact y_not_mem_middle (h₀ ▸ y_mem_initial)

end Cslib.Databases.FDChaseTests
