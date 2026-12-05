/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.CSPObservations

/-! Regression tests for extracting CSP observations from small transition systems. -/

namespace Cslib.LTS

local notation "tick" => (none : Option Bool)
local notation "a₀" => (some false : Option Bool)
local notation "a₁" => (some true : Option Bool)

/- The only transition is `false` --a₀--> `true`. -/
private def prefixStop : LTS Bool (Option (Option Bool)) where
  Tr := fun
    | false, some (some false), true => True
    | _, _, _ => False

/- The initial state offers a₀, tick and a silent self-loop. The state after tick still offers a₁,
so the post-termination rule cannot be inferred from it being deadlocked. -/
private def offerTick : LTS Bool (Option (Option Bool)) where
  Tr := fun
    | false, none, false => True
    | false, some (some false), true => True
    | false, some none, true => True
    | true, some (some true), true => True
    | _, _, _ => False

/- `0` --τ--> `1` --a₀--> `2` --τ--> `2`, with no other transitions. -/
private def prefixDivergence : LTS (Fin 3) (Option (Option Bool)) where
  Tr p a q := (p = 0 ∧ a = none ∧ q = 1) ∨ (p = 1 ∧ a = some a₀ ∧ q = 2) ∨
    (p = 2 ∧ a = none ∧ q = 2)

private theorem eq_of_empty_run {lts : LTS Bool (Option (Option Bool))} {p q : Bool}
    (hstay : ∀ r r', lts.Tr r none r' → r = r') (h : lts.SMTr p [] q) : p = q := by
  have ht := sMTr_τSTr_iff.mpr h
  clear h
  induction ht with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstay _ _ hstep)

/- Empty traces need no transition. A stable state refuses precisely sets disjoint from its
outgoing labels; taking the sole ordinary transition reaches a state that can refuse everything. -/
example : [] ∈ (prefixStop.cspObservations false).1.1 := by
  exact mem_csp_traces_iff.mpr ⟨⟨[], .inl rfl⟩, false, SMTr.refl _ _⟩

example : ([], ({a₁, tick} : Set (Option Bool))) ∈ (prefixStop.cspObservations false).1.2 := by
  apply mem_csp_failures_iff.mpr
  refine ⟨⟨[], .inl rfl⟩, false, SMTr.refl _ _, .inr (.inl ⟨?_, ?_, ?_⟩)⟩
  · simp [HasOutLabel, prefixStop]
  · simp [HasOutLabel, prefixStop]
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> simp [HasOutLabel, prefixStop]

example : ([], ({a₀} : Set (Option Bool))) ∉ (prefixStop.cspObservations false).1.2 := by
  intro h
  obtain ⟨_, q, hrun, hlast | ⟨_, _, hdisj⟩ | ⟨htick, _⟩⟩ := mem_csp_failures_iff.mp h
  · cases hlast
  · have heq := eq_of_empty_run (lts := prefixStop)
      (fun p q hstep => by cases p <;> cases q <;> simp [prefixStop] at hstep) hrun
    subst q
    exact hdisj a₀ (by simp) ⟨true, trivial⟩
  · simp [HasOutLabel, prefixStop] at htick

example : ([a₀], (Set.univ : Set (Option Bool))) ∈ (prefixStop.cspObservations false).1.2 := by
  apply mem_csp_failures_iff.mpr
  refine ⟨⟨[false], .inl rfl⟩, true, SMTr.fromMTr (.single _ trivial),
    .inr (.inl ⟨?_, ?_, ?_⟩)⟩
  · simp [HasOutLabel, prefixStop]
  · simp [HasOutLabel, prefixStop]
  · intro a _
    cases a with
    | none => simp [HasOutLabel, prefixStop]
    | some b => cases b <;> simp [HasOutLabel, prefixStop]

/- An offer of tick allows refusal of ordinary events even in the presence of a silent loop,
but does not allow refusing tick itself. -/
example : ([], ({a₀} : Set (Option Bool))) ∈ (offerTick.cspObservations false).1.2 := by
  exact mem_csp_failures_iff.mpr
    ⟨⟨[], .inl rfl⟩, false, SMTr.refl _ _, .inr (.inr ⟨⟨true, trivial⟩, by simp⟩)⟩

example : ([], ({tick} : Set (Option Bool))) ∉ (offerTick.cspObservations false).1.2 := by
  intro h
  obtain ⟨_, q, hrun, hlast | ⟨htau, _, _⟩ | ⟨_, hnotin⟩⟩ := mem_csp_failures_iff.mp h
  · cases hlast
  · have heq := eq_of_empty_run (lts := offerTick)
      (fun p q hstep => by cases p <;> cases q <;> simp [offerTick] at hstep ⊢) hrun
    subst q
    exact htau ⟨false, trivial⟩
  · exact hnotin (by simp)

example : ([tick], (Set.univ : Set (Option Bool))) ∈ (offerTick.cspObservations false).1.2 := by
  exact mem_csp_failures_iff.mpr
    ⟨⟨[], .inr rfl⟩, true, SMTr.fromMTr (.single _ trivial), .inl rfl⟩

/- The underlying LTS can step after tick, but the observation cannot record that event. -/
example : offerTick.MTr false [some tick, some a₁] true := by
  exact .stepL (s2 := true) trivial (.single _ trivial)

example : [tick, a₁] ∉ (offerTick.cspObservations false).1.1 := by
  intro h
  obtain ⟨⟨u, hu | hu⟩, _⟩ := mem_csp_traces_iff.mp h <;> cases u <;> simp at hu

/- Reaching `2` along a₀ requires taking the initial silent step first. There is no actual
termination step, but divergence admits an arbitrary suffix, including one ending in tick. -/
private theorem weak_prefix : prefixDivergence.SMTr 0 [some a₀] 2 := by
  apply (sMTr_iff_exists_mTr_filter (by simp [HasTau.τ])).mpr
  exact ⟨[none, some a₀], rfl, .stepL (Or.inl ⟨rfl, rfl, rfl⟩)
    (.single _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩

private theorem divergence_at_two : prefixDivergence.Divergent 2 := by
  exact ⟨⟨fun _ => 2⟩, ⟨fun _ => none⟩,
    fun _ => Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl, fun _ => rfl⟩

example : [a₀] ∈ (prefixDivergence.cspObservations 0).1.1 :=
  mem_csp_traces_iff.mpr ⟨⟨[false], .inl rfl⟩, 2, weak_prefix⟩

private theorem divergence_prefix : [a₀] ∈ (prefixDivergence.cspObservations 0).2.1 :=
  mem_csp_divergences_iff.mpr ⟨[false], [], rfl, ⟨[], .inl rfl⟩, 2, weak_prefix, divergence_at_two⟩

private theorem divergence_suffix : [a₀, a₁, tick] ∈ (prefixDivergence.cspObservations 0).2.1 :=
  mem_csp_divergences_iff.mpr
    ⟨[false], [a₁, tick], rfl, ⟨[true], .inr rfl⟩, 2, weak_prefix, divergence_at_two⟩

example : [a₀, a₁, tick] ∉ (prefixDivergence.cspObservations 0).1.1 := by
  intro h
  obtain ⟨_, q, hrun⟩ := mem_csp_traces_iff.mp h
  obtain ⟨labels, hfilter, hmtr⟩ :=
    (sMTr_iff_exists_mTr_filter (by simp [HasTau.τ])).mp hrun
  have htick : some tick ∈ labels := by
    have hmem : some tick ∈ ([a₀, a₁, tick].map some) := by simp
    rw [← hfilter] at hmem
    exact List.mem_of_mem_filter hmem
  have hnoTick : ∀ {p q labels}, prefixDivergence.MTr p labels q → some tick ∉ labels := by
    intro p q labels h
    induction h with
    | refl => simp
    | stepL hstep _ ih =>
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => by simp [← heq, prefixDivergence] at hstep, ih⟩
  exact hnoTick hmtr htick

/- A finite ordinary transition and deadlock do not give an infinite silent run. -/
example : [] ∉ (prefixStop.cspObservations false).2.1 := by
  intro h
  obtain ⟨_, _, _, _, _, _, ss, labels, exec, _, silent⟩ := mem_csp_divergences_iff.mp h
  have hstep := exec 0
  rw [silent 0] at hstep
  generalize ss 0 = x, ss (0 + 1) = y at hstep
  cases x <;> cases y <;> simp [HasTau.τ, prefixStop] at hstep

/- Even from a divergent state, the flooded semantics cannot record an event after tick. -/
example : [tick, a₁] ∉ (offerTick.cspObservations false).2.2.1 := by
  intro h
  rcases mem_csp_flooded_traces_iff.mp h with htrace | hdiv
  · obtain ⟨⟨u, hu | hu⟩, _⟩ := mem_csp_traces_iff.mp htrace <;> cases u <;> simp at hu
  · obtain ⟨u, v, heq, ⟨w, hw | hw⟩, _⟩ := mem_csp_divergences_iff.mp hdiv
    · rw [hw, ← List.map_append] at heq
      generalize u ++ w = uw at heq
      cases uw <;> simp at heq
    · rw [hw, ← List.append_assoc, ← List.map_append] at heq
      generalize u ++ w = uw at heq
      cases uw <;> simp at heq

/- Public API client: flooding keeps actual traces and adds all failures on divergent traces. -/
example : [] ∈ (prefixStop.cspObservations false).2.2.1 :=
  mem_csp_flooded_traces_iff.mpr (.inl <| mem_csp_traces_iff.mpr
    ⟨⟨[], .inl rfl⟩, false, SMTr.refl _ _⟩)

example : [a₀, a₁, tick] ∈ (prefixDivergence.cspObservations 0).2.2.1 :=
  mem_csp_flooded_traces_iff.mpr (.inr divergence_suffix)

example (X : Set (Option Bool)) :
    ([a₀, a₁, tick], X) ∈ (prefixDivergence.cspObservations 0).2.2.2 :=
  mem_csp_flooded_failures_iff.mpr (.inr divergence_suffix)

/- After a₀ the only possible endpoint is `2`: the sole a₀ step goes there and any
subsequent silent steps stay there. Its silent self-loop rules out a raw failure even with
an empty refusal set, while the divergence adds that same pair to the flooded failures. -/
example : ([a₀], (∅ : Set (Option Bool))) ∉ (prefixDivergence.cspObservations 0).1.2 := by
  intro h
  obtain ⟨_, q, hrun, hlast | ⟨hnoTau, _, _⟩ | ⟨htick, _⟩⟩ := mem_csp_failures_iff.mp h
  · cases hlast
  · have staysAtTwo {t : Fin 3} (ht : prefixDivergence.τSTr 2 t) : t = 2 := by
      induction ht with
      | refl => rfl
      | tail _ hstep ih =>
          rw [ih] at hstep
          simpa [Tr.toRelation, HasTau.τ, prefixDivergence] using hstep
    have hq : q = 2 := by
      cases hrun with
      | stepL hhead htail =>
          cases hhead with
          | tr _ ha₀ hpost =>
              simp [prefixDivergence] at ha₀
              rw [ha₀.2] at hpost
              exact staysAtTwo (hpost.trans (sMTr_τSTr_iff.mpr htail))
    subst q
    exact hnoTau ⟨2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · simp [HasOutLabel, prefixDivergence] at htick

example : ([a₀], (∅ : Set (Option Bool))) ∈ (prefixDivergence.cspObservations 0).2.2.2 :=
  mem_csp_flooded_failures_iff.mpr (.inr divergence_prefix)

end Cslib.LTS
