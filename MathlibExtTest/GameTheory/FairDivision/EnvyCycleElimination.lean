/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.FairDivision.EnvyCycleElimination

namespace MathlibExtTest.GameTheory.FairDivision.EnvyCycleElimination

open MathlibExt.GameTheory.FairDivision
open MathlibExt.GameTheory.FairDivision.EnvyCycleElimination

private noncomputable def pairValue (_ : Bool) (s : Finset Bool) : ℝ :=
  if false ∈ s ∧ true ∈ s then 3 else 0

private theorem pairValue_mono (i : Bool) : Monotone (pairValue i) := by
  intro s t h
  by_cases hs : false ∈ s ∧ true ∈ s
  · simp [pairValue, hs, h hs.1, h hs.2]
  · by_cases ht : false ∈ t ∧ true ∈ t <;> norm_num [pairValue, hs, ht]

private def initial : Bool → Option Bool
  | false => some false
  | true => none

private theorem initial_bundle_false : Indivisible.bundle initial (some false) = {false} := by
  ext x
  simp only [Indivisible.bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x <;> simp [initial]

private theorem initial_bundle_true : Indivisible.bundle initial (some true) = ∅ := by
  ext x
  simp only [Indivisible.bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x <;> simp [initial]

private theorem initial_source : IsSource pairValue initial false := by
  apply isSource_iff.mpr
  intro i
  cases i <;> simp [initial_bundle_false, initial_bundle_true, pairValue]

private theorem initial_ef1 : IsEF1 pairValue initial := by
  apply isEF1_iff.mpr
  intro i j hj
  cases j
  · rw [initial_bundle_false]
    refine ⟨false, Finset.mem_singleton_self _, ?_⟩
    cases i <;> simp [initial_bundle_false, initial_bundle_true, pairValue]
  · rw [initial_bundle_true] at hj
    exact (Finset.not_nonempty_empty hj).elim

/-- A genuinely nonadditive bundle gains three after the second good, but zero from either
singleton. Giving the second good to a source creates positive envy and still preserves EF1. -/
example :
    pairValue true {false} = 0 ∧ pairValue true {true} = 0 ∧
      pairValue true (Indivisible.bundle (give initial true false) (some false)) = 3 ∧
      Envy pairValue (give initial true false) true false ∧
      IsEF1 pairValue (give initial true false) := by
  have hl : Indivisible.bundle (give initial true false) (some false) = {true, false} := by
    rw [bundle_give_self initial true false rfl, initial_bundle_false]
  have hr : Indivisible.bundle (give initial true false) (some true) = ∅ := by
    rw [bundle_give_of_ne initial true rfl Bool.false_ne_true, initial_bundle_true]
  refine ⟨by simp [pairValue], by simp [pairValue], by simp [hl, pairValue], ?_,
    isEF1_give pairValue_mono initial_ef1 rfl initial_source⟩
  apply envy_iff.mpr
  norm_num [hl, hr, pairValue]

private noncomputable def opposite (i : Bool) (s : Finset Bool) : ℝ :=
  if (!i) ∈ s then 1 else 0

private def own (g : Bool) : Option Bool := some g

private theorem own_bundle (i : Bool) : Indivisible.bundle own (some i) = {i} := by
  ext g
  simp [own, Indivisible.bundle]

private theorem opposite_no_source : ¬ ∃ i, IsSource opposite own i := by
  rintro ⟨i, hi⟩
  cases i
  · have h := isSource_iff.mp hi true
    norm_num [own_bundle, opposite] at h
  · have h := isSource_iff.mp hi false
    norm_num [own_bundle, opposite] at h

/-- Each agent strictly prefers the other's bundle. The procedure cannot stop immediately,
and its rotation count is bounded by the two possible directed edges. -/
example : ∃ A n, Clears opposite own A n ∧ 0 < n ∧ n ≤ 2 := by
  obtain ⟨A, n, h⟩ := exists_clears opposite own
  refine ⟨A, n, h, ?_, ?_⟩
  · cases h with
    | stopped _ h => exact (opposite_no_source h).elim
    | rotate => omega
  · have h₁ := h.spec.2.2.2
    have h₂ := card_envyEdges_le opposite own
    norm_num [Fintype.card_bool] at h₂
    omega

/-- The maximum marginal of the complementary pair valuation is attained by adding `true`
to the singleton `{false}`. Neither good is worth anything on its own. -/
private theorem pairValue_maximum (i : Bool) : maximumMarginal (pairValue i) = 3 := by
  apply le_antisymm
  · rw [maximumMarginal_le_iff]
    refine ⟨by norm_num, fun g s => ?_⟩
    have h₁ : pairValue i (insert g s) ≤ 3 := by
      unfold pairValue
      split_ifs <;> norm_num
    have h₂ : 0 ≤ pairValue i s := by
      unfold pairValue
      split_ifs <;> norm_num
    exact (sub_le_self _ h₂).trans h₁
  · simpa [pairValue] using marginal_le_maximum (pairValue i) true {false}

/-- The complete run on both goods is EF1, uses at most four rotations, and every envy gap
is bounded by the computed maximum marginal of three. -/
example : ∃ A n, Run pairValue [true, false] (fun _ => none) A n ∧
    (∀ g, ∃ i, A g = some i) ∧ IsEF1 pairValue A ∧ n ≤ 4 ∧
    ∀ i j, pairValue i (Indivisible.bundle A (some j)) -
      pairValue i (Indivisible.bundle A (some i)) ≤ 3 := by
  have hn : ([true, false] : List Bool).Nodup := by decide
  have ha (g : Bool) : g ∈ [true, false] := by cases g <;> decide
  obtain ⟨A, n, hr, hcomplete, hEF1, hbound, hgap⟩ :=
    envyCycleElimination pairValue pairValue_mono [true, false] hn ha
  refine ⟨A, n, hr, hcomplete, hEF1, ?_, fun i j => ?_⟩
  · simpa only [Fintype.card_bool] using hbound
  · simpa only [pairValue_maximum] using hgap i j

/-- The legal path that gives both goods to agent `false` is maximal. Its unassigned list is
empty and the resulting run satisfies the uniform EF1, rotation-count and envy-gap bounds. -/
example : ∃ k, Run pairValue [false, true] (fun _ => none) (give initial true false) k ∧
    k ≤ 4 ∧ IsEF1 pairValue (give initial true false) ∧
    ∀ i j, pairValue i (Indivisible.bundle (give initial true false) (some j)) -
      pairValue i (Indivisible.bundle (give initial true false) (some i)) ≤ 3 := by
  let A₀ : Bool → Option Bool := fun _ => none
  have hsource : IsSource pairValue A₀ false := isSource_empty pairValue false
  have hinitial : give A₀ false false = initial := by
    funext x
    cases x <;> simp [give_apply, A₀, initial]
  have first : Step pairValue ([false, true], A₀) ([true], initial) := by
    rw [← hinitial]
    exact .assign hsource rfl
  have second : Step pairValue ([true], initial) ([], give initial true false) :=
    .assign initial_source rfl
  have path : Relation.ReflTransGen (Step pairValue) ([false, true], A₀)
      ([], give initial true false) := (Relation.ReflTransGen.single first).tail second
  have hn : ([false, true] : List Bool).Nodup := by decide
  have ha (g : Bool) : g ∈ [false, true] := by cases g <;> decide
  obtain ⟨_, maximal, _, every⟩ := envyCycleElimination_allRuns pairValue pairValue_mono _ hn ha
  obtain ⟨_, k, hk⟩ := maximal _ path (fun _ step => by cases step)
  obtain ⟨_, hEF1, hbound, hgap⟩ := every _ _ hk
  refine ⟨k, hk, ?_, hEF1, fun i j => ?_⟩
  · simpa only [Fintype.card_bool] using hbound
  · simpa only [pairValue_maximum] using hgap i j

end MathlibExtTest.GameTheory.FairDivision.EnvyCycleElimination
