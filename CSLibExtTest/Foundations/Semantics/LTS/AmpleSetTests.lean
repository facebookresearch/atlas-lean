/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.AmpleSet
public import Mathlib.Basic.Finite.Prod

/-!
# Ample-set conditions on a two-toggle system

A two-toggle system over `Bool × Bool`: action `0` toggles the first component
and action `1` toggles the second. The observation sees only the second
component, so action `0` is a stutter action. Tests independence, reduced
reachability, all four conditions A1-A4 on the two-toggle system, plus three
one-purpose systems exhibiting an A3 failure (observation change), an A4
failure (two-state cycle), and an A2 failure that a one-step check would pass.
-/

@[expose] public section

namespace Cslib.LTS.AmpleSetTests

/-- Two toggles: action `0` flips `x`, action `1` flips `y`. -/
def toggleLTS : LTS (Bool × Bool) (Fin 2) :=
  ⟨fun s a t => (a = 0 ∧ t = (!s.1, s.2)) ∨ (a = 1 ∧ t = (s.1, !s.2))⟩

/-- Characterization of the toggle transitions. -/
theorem toggleTr_iff (s : Bool × Bool) (a : Fin 2) (t : Bool × Bool) :
    toggleLTS.Tr s a t ↔
      (a = 0 ∧ t = (!s.1, s.2)) ∨ (a = 1 ∧ t = (s.1, !s.2)) :=
  Iff.rfl

/-- The two-toggle system, observing only the second component. -/
def toggleSystem : AmpleSystem (Bool × Bool) (Fin 2) (Fin 1) where
  lts := toggleLTS
  det := ⟨fun s a s₁ s₂ h₁ h₂ => by
    rw [toggleTr_iff] at h₁ h₂
    rcases h₁ with (⟨ha₁, hs₁⟩ | ⟨ha₁, hs₁⟩) <;>
      rcases h₂ with (⟨ha₂, hs₂⟩ | ⟨ha₂, hs₂⟩)
    · rw [hs₁, hs₂]
    · rw [ha₁] at ha₂; exact absurd ha₂ (by decide)
    · rw [ha₂] at ha₁; exact absurd ha₁ (by decide)
    · rw [hs₁, hs₂]⟩
  Init := {(false, false)}
  L := fun s => if s.2 then {0} else ∅
  terminal_free := fun s =>
    ⟨0, (!s.1, s.2), (toggleTr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Characterization of the system transitions. -/
theorem toggleSystem_tr_iff (s : Bool × Bool) (a : Fin 2) (t : Bool × Bool) :
    toggleSystem.lts.Tr s a t ↔
      (a = 0 ∧ t = (!s.1, s.2)) ∨ (a = 1 ∧ t = (s.1, !s.2)) :=
  Iff.rfl

/-- Ample selection: only the stutter toggle where `x` is false. -/
def ampleToggle : Bool × Bool → Set (Fin 2) :=
  fun s => if s.1 = false then {0} else {0, 1}

/-- Every action is enabled in every toggle state. -/
theorem toggle_mem_outgoing (s : Bool × Bool) (a : Fin 2) :
    a ∈ toggleSystem.lts.outgoingLabels s := by
  revert a
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · exact ⟨(!s.1, s.2), (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨(s.1, !s.2), (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Every toggle state enables all actions. -/
theorem toggle_outgoing (s : Bool × Bool) :
    toggleSystem.lts.outgoingLabels s = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro a
  exact toggle_mem_outgoing s a

/-- The full action set over `Fin 2`. -/
theorem toggle_univ : ({0, 1} : Set (Fin 2)) = Set.univ := by
  rw [Set.eq_univ_iff_forall, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> simp

/-- The two toggles are independent. -/
theorem toggle_independent : Independent toggleSystem.lts 0 1 := by
  intro s sa sb ha hb
  rw [toggleSystem_tr_iff] at ha hb
  obtain (⟨_, rfl⟩ | ⟨h01, _⟩) := ha
  · obtain (⟨h10, _⟩ | ⟨_, rfl⟩) := hb
    · exact absurd h10 (by decide)
    · refine ⟨(!s.1, !s.2), ?_, ?_⟩
      · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
      · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd h01 (by decide)

/-- The independence diamond at `(false, false)` lands at `(true, true)`. -/
theorem toggle_commute :
    ∃ u, toggleSystem.lts.Tr (true, false) 1 u ∧
      toggleSystem.lts.Tr (false, true) 0 u ∧ u = (true, true) := by
  have ha : toggleSystem.lts.Tr (false, false) 0 (true, false) :=
    (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hb : toggleSystem.lts.Tr (false, false) 1 (false, true) :=
    (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨u, hu1, hu0⟩ := toggle_independent ha hb
  have hbase : toggleSystem.lts.Tr (true, false) 1 (true, true) :=
    (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  have e : u = (true, true) := Deterministic.eq_of_tr hu1 hbase
  exact ⟨u, hu1, hu0, e⟩

/-- Action `0` never changes the observed component. -/
theorem toggle_stutter_a : IsStutterAction toggleSystem.lts toggleSystem.L 0 := by
  intro s t h
  rw [toggleSystem_tr_iff] at h
  obtain (⟨_, rfl⟩ | ⟨h01, _⟩) := h
  · exact rfl
  · exact absurd h01 (by decide)

/-- Every toggle state is reachable through the ample selection. -/
theorem toggle_reducedReachable_all (s : Bool × Bool) :
    toggleSystem.ReducedReachable ampleToggle s := by
  have hmem : (false, false) ∈ toggleSystem.Init := rfl
  have h00 : toggleSystem.ReducedReachable ampleToggle (false, false) :=
    toggleSystem.reducedReachable_initial ampleToggle hmem
  have step1 :
      (toggleSystem.reduced ampleToggle).Tr (false, false) 0 (true, false) := by
    rw [toggleSystem.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · simp [ampleToggle]
  have h10 : toggleSystem.ReducedReachable ampleToggle (true, false) :=
    toggleSystem.reducedReachable_step ampleToggle h00 step1
  have step2 :
      (toggleSystem.reduced ampleToggle).Tr (true, false) 1 (true, true) := by
    rw [toggleSystem.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    · simp [ampleToggle]
  have h11 : toggleSystem.ReducedReachable ampleToggle (true, true) :=
    toggleSystem.reducedReachable_step ampleToggle h10 step2
  have step3 :
      (toggleSystem.reduced ampleToggle).Tr (true, true) 0 (false, true) := by
    rw [toggleSystem.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · simp [ampleToggle]
  have h01 : toggleSystem.ReducedReachable ampleToggle (false, true) :=
    toggleSystem.reducedReachable_step ampleToggle h11 step3
  obtain ⟨b₁, b₂⟩ := s
  cases b₁ <;> cases b₂
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- The ample selection is nonempty and enabled everywhere. -/
theorem toggle_A1 : toggleSystem.CondA1 ampleToggle := by
  intro s _
  obtain ⟨b₁, b₂⟩ := s
  cases b₁
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · simp [ampleToggle]
    · intro a _
      exact toggle_mem_outgoing _ a
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · simp [ampleToggle]
    · intro a _
      exact toggle_mem_outgoing _ a

/-- Partial selections contain only the stutter action. -/
theorem toggle_A3 : toggleSystem.CondA3 ampleToggle := by
  intro s _ hne a ha
  obtain ⟨b₁, b₂⟩ := s
  cases b₁
  · have hamp : ampleToggle (false, b₂) = ({0} : Set (Fin 2)) := rfl
    rw [hamp, Set.mem_singleton_iff] at ha
    subst ha
    exact toggle_stutter_a
  · have hfull : ampleToggle (true, b₂) =
        toggleSystem.lts.outgoingLabels (true, b₂) := by
      rw [toggle_outgoing, ← toggle_univ]
      exact rfl
    exact absurd hfull hne

/-- The `y` toggle fires from the initial state but is pruned by the selection. -/
theorem toggle_pruned_edge :
    toggleSystem.lts.Tr (false, false) 1 (false, true) ∧
      ¬(toggleSystem.reduced ampleToggle).Tr (false, false) 1 (false, true) := by
  refine ⟨?_, ?_⟩
  · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  · intro h
    rw [toggleSystem.reduced_tr] at h
    obtain ⟨-, hm⟩ := h
    have hamp : ampleToggle (false, false) = ({0} : Set (Fin 2)) := rfl
    rw [hamp, Set.mem_singleton_iff] at hm
    exact absurd hm (by decide)

/-- Every `Fin 2` element is `0` or `1`. -/
theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.isLt
  have h01 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h01 with h | h
  · exact Or.inl (Fin.ext_iff.mpr h)
  · exact Or.inr (Fin.ext_iff.mpr h)

/-- Every `Fin 4` element is `0`, `1`, `2` or `3`. -/
theorem fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  have hlt : s.val < 4 := s.isLt
  have h0123 : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
  rcases h0123 with h | h | h | h
  · exact Or.inl (Fin.ext_iff.mpr h)
  · exact Or.inr (Or.inl (Fin.ext_iff.mpr h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext_iff.mpr h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext_iff.mpr h)))

/-- The ample selection satisfies A2 over avoiding runs. -/
theorem toggle_A2 : toggleSystem.CondA2 ampleToggle := by
  intro s _ w t hmtr havoid a haw b hb
  obtain ⟨b₁, b₂⟩ := s
  cases b₁
  · have hamp : ampleToggle (false, b₂) = ({0} : Set (Fin 2)) := rfl
    rw [hamp, Set.mem_singleton_iff] at hb
    subst hb
    rcases fin2_cases a with rfl | rfl
    · intro x y₁ y₂ h₁ h₂; exact False.elim (havoid 0 haw (by simp [ampleToggle]))
    · apply Independent.symm; exact toggle_independent
  · have hfull : ampleToggle (true, b₂) =
        toggleSystem.lts.outgoingLabels (true, b₂) := by
      rw [toggle_outgoing, ← toggle_univ]
      exact rfl
    cases w with
    | nil => cases haw
    | cons hd tl =>
      rw [MTr.cons_iff] at hmtr
      obtain ⟨s', hhead, _⟩ := hmtr
      have hmem : hd ∈ toggleSystem.lts.outgoingLabels (true, b₂) := ⟨s', hhead⟩
      have hhd : hd ∈ hd :: tl := by simp
      have hnot : hd ∉ ampleToggle (true, b₂) := havoid hd hhd
      rw [hfull] at hnot
      intro x y₁ y₂ h₁ h₂; exact False.elim (hnot hmem)

/-- The ample selection satisfies A4 over reduced cycles. -/
theorem toggle_A4 : toggleSystem.CondA4 ampleToggle := by
  intro s w _ hne hmtr c _hex
  rcases fin2_cases c with rfl | rfl
  · refine ⟨[], w, s, rfl, MTr.refl, ?_⟩
    obtain ⟨b₁, b₂⟩ := s
    cases b₁ <;> simp [ampleToggle]
  · obtain ⟨b₁, b₂⟩ := s
    cases b₁
    · cases w with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        rw [MTr.cons_iff] at hmtr
        obtain ⟨s', hhead, _⟩ := hmtr
        rw [toggleSystem.reduced_tr] at hhead
        have htr := hhead.1
        have hsel := hhead.2
        have hamp : ampleToggle (false, b₂) = ({0} : Set (Fin 2)) := rfl
        rw [hamp, Set.mem_singleton_iff] at hsel
        subst hsel
        rw [toggleSystem_tr_iff] at htr
        obtain (⟨_, hs'⟩ | ⟨h01, _⟩) := htr
        · have hs'' : s' = (true, b₂) := hs'
          subst hs''
          refine ⟨[0], tl, (true, b₂), rfl, MTr.single _ hhead, ?_⟩
          simp [ampleToggle]
        · exact absurd h01 (by decide)
    · refine ⟨[], w, (true, b₂), rfl, MTr.refl, ?_⟩
      simp [ampleToggle]

/-- The toggle system satisfies all four ample conditions. -/
theorem toggle_ampleConditions : toggleSystem.AmpleConditions ampleToggle :=
  ⟨toggle_A1, toggle_A2, toggle_A3, toggle_A4⟩

/-- A second pruned edge: the `y` toggle at `(false, true)` is cut. -/
theorem toggle_pruned_edge' :
    toggleSystem.lts.Tr (false, true) 1 (false, false) ∧
      ¬(toggleSystem.reduced ampleToggle).Tr (false, true) 1 (false, false) := by
  refine ⟨?_, ?_⟩
  · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  · intro h
    rw [toggleSystem.reduced_tr] at h
    obtain ⟨-, hm⟩ := h
    have hamp : ampleToggle (false, true) = ({0} : Set (Fin 2)) := rfl
    rw [hamp, Set.mem_singleton_iff] at hm
    exact absurd hm (by decide)

/-- The toggle system observing the first component instead. -/
def obsXSystem : AmpleSystem (Bool × Bool) (Fin 2) (Fin 1) where
  lts := toggleLTS
  det := toggleSystem.det
  Init := {(false, false)}
  L := fun s => if s.1 then {0} else ∅
  terminal_free := toggleSystem.terminal_free

/-- Observing `x` breaks A3: action `0` is selected but not stutter. -/
theorem obsX_not_A3 : ¬ obsXSystem.CondA3 ampleToggle := by
  intro hA3
  have hreach : obsXSystem.ReducedReachable ampleToggle (false, false) :=
    obsXSystem.reducedReachable_initial ampleToggle rfl
  have hne : ampleToggle (false, false) ≠
      obsXSystem.lts.outgoingLabels (false, false) := by
    intro heq
    have h1out : (1 : Fin 2) ∈ obsXSystem.lts.outgoingLabels (false, false) :=
      ⟨(false, true), (toggleTr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    rw [← heq] at h1out
    have hamp : ampleToggle (false, false) = ({0} : Set (Fin 2)) := rfl
    rw [hamp, Set.mem_singleton_iff] at h1out
    exact absurd h1out (by decide)
  have h0mem : (0 : Fin 2) ∈ ampleToggle (false, false) := by simp [ampleToggle]
  have hst := hA3 (false, false) hreach hne 0 h0mem
  have htr : obsXSystem.lts.Tr (false, false) 0 (true, false) :=
    (toggleTr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have heq := hst _ _ htr
  have hL0 : obsXSystem.L (false, false) = (∅ : Set (Fin 1)) := rfl
  have hL1 : obsXSystem.L (true, false) = ({0} : Set (Fin 1)) := rfl
  rw [hL0, hL1] at heq
  have hmem : (0 : Fin 1) ∈ ({0} : Set (Fin 1)) := by simp
  rw [← heq] at hmem
  simp at hmem

/-- Always selecting `{0}` breaks A4 on the `[0, 0]` closed walk. -/
theorem alwaysA_not_A4 : ¬ toggleSystem.CondA4 (fun _ => {0}) := by
  intro hA4
  have hreach : toggleSystem.ReducedReachable (fun _ => {0}) (false, false) :=
    toggleSystem.reducedReachable_initial _ rfl
  have hne : ([0, 0] : List (Fin 2)) ≠ [] := by decide
  have hstep1 : (toggleSystem.reduced (fun _ => {0})).Tr (false, false) 0
      (true, false) := by
    rw [toggleSystem.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · simp
  have hstep2 : (toggleSystem.reduced (fun _ => {0})).Tr (true, false) 0
      (false, false) := by
    rw [toggleSystem.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (toggleSystem_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · simp
  have hmtr : (toggleSystem.reduced (fun _ => {0})).MTr (false, false) [0, 0]
      (false, false) :=
    MTr.stepL hstep1 (MTr.stepL hstep2 MTr.refl)
  have hhas : toggleSystem.lts.HasOutLabel (false, false) 1 :=
    ⟨(false, true), (toggleSystem_tr_iff _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hex : ∃ w₁ w₂ v, [0, 0] = w₁ ++ w₂ ∧
      (toggleSystem.reduced (fun _ => {0})).MTr (false, false) w₁ v ∧
      toggleSystem.lts.HasOutLabel v 1 :=
    ⟨[], [0, 0], (false, false), rfl, MTr.refl, hhas⟩
  obtain ⟨w₁, w₂, v, -, -, hmem⟩ := hA4 (false, false) [0, 0] hreach hne hmtr 1 hex
  have h10 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hmem
  rw [Set.mem_singleton_iff] at h10
  exact absurd h10 (by decide)

/-- Two-vertex cycle: action `0` swaps the vertices, action `1` loops at `0`. -/
def cycle2LTS : LTS (Fin 2) (Fin 2) :=
  ⟨fun s a t =>
    (s = 0 ∧ a = 0 ∧ t = 1) ∨
    (s = 1 ∧ a = 0 ∧ t = 0) ∨
    (s = 0 ∧ a = 1 ∧ t = 0)⟩

/-- Characterization of the two-vertex cycle transitions. -/
theorem cycle2Tr_iff (s : Fin 2) (a : Fin 2) (t : Fin 2) :
    cycle2LTS.Tr s a t ↔
    (s = 0 ∧ a = 0 ∧ t = 1) ∨
    (s = 1 ∧ a = 0 ∧ t = 0) ∨
    (s = 0 ∧ a = 1 ∧ t = 0) :=
  Iff.rfl

/-- Action `0` moves `0` to `1`. -/
theorem cycle2_fwd : cycle2LTS.Tr 0 0 1 :=
  (cycle2Tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Action `0` moves `1` to `0`. -/
theorem cycle2_back : cycle2LTS.Tr 1 0 0 :=
  (cycle2Tr_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- Action `1` self-loops at `0`. -/
theorem cycle2_loop : cycle2LTS.Tr 0 1 0 :=
  (cycle2Tr_iff _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- The two-vertex cycle is deterministic. -/
theorem cycle2_det : cycle2LTS.Deterministic := by
  constructor
  intro s a s₁ s₂ h₁ h₂
  rw [cycle2Tr_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp at h₂ <;> exact h₂.symm

/-- The two-vertex cycle has no terminal states. -/
theorem cycle2_terminal_free : ∀ s, ∃ a t, cycle2LTS.Tr s a t := by
  intro s
  rcases fin2_cases s with rfl | rfl
  · exact ⟨0, 1, cycle2_fwd⟩
  · exact ⟨0, 0, cycle2_back⟩

/-- The two-vertex cycle system with constant empty observation. -/
def cycle2System : AmpleSystem (Fin 2) (Fin 2) (Fin 1) where
  lts := cycle2LTS
  det := cycle2_det
  Init := {0}
  L := fun _ => ∅
  terminal_free := cycle2_terminal_free

/-- Characterization of the two-vertex cycle system transitions. -/
theorem cycle2System_tr_iff (s : Fin 2) (a : Fin 2) (t : Fin 2) :
    cycle2System.lts.Tr s a t ↔
    (s = 0 ∧ a = 0 ∧ t = 1) ∨
    (s = 1 ∧ a = 0 ∧ t = 0) ∨
    (s = 0 ∧ a = 1 ∧ t = 0) :=
  Iff.rfl

/-- Action `1` is enabled at vertex `0`. -/
theorem cycle2_one_enabled_zero : cycle2System.lts.HasOutLabel 0 1 :=
  ⟨0, cycle2_loop⟩

/-- Action `1` is not enabled at vertex `1`. -/
theorem cycle2_one_not_enabled_one : ¬ cycle2System.lts.HasOutLabel 1 1 := by
  intro h
  obtain ⟨t, ht⟩ := h
  simp [cycle2System_tr_iff] at ht

/-- Constant `{0}` fails A4 on the `[0, 0]` closed walk: action `1` is enabled at
exactly one of the two vertices and selected at neither, so A4 rejects the selection
even though action `1` is not enabled everywhere on the cycle. -/
theorem cycle2_not_A4 : ¬ cycle2System.CondA4 (fun _ => {0}) := by
  intro hA4
  have hreach : cycle2System.ReducedReachable (fun _ => {0}) 0 :=
    cycle2System.reducedReachable_initial _ rfl
  have hne : ([0, 0] : List (Fin 2)) ≠ [] := by decide
  have hstep1 : (cycle2System.reduced (fun _ => {0})).Tr 0 0 1 := by
    rw [cycle2System.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (cycle2System_tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
    · simp
  have hstep2 : (cycle2System.reduced (fun _ => {0})).Tr 1 0 0 := by
    rw [cycle2System.reduced_tr]
    refine ⟨?_, ?_⟩
    · exact (cycle2System_tr_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · simp
  have hmtr : (cycle2System.reduced (fun _ => {0})).MTr 0 [0, 0] 0 :=
    MTr.stepL hstep1 (MTr.stepL hstep2 MTr.refl)
  have hex : ∃ w₁ w₂ v, [0, 0] = w₁ ++ w₂ ∧
      (cycle2System.reduced (fun _ => {0})).MTr 0 w₁ v ∧
      cycle2System.lts.HasOutLabel v 1 :=
    ⟨[], [0, 0], 0, rfl, MTr.refl, cycle2_one_enabled_zero⟩
  obtain ⟨w₁, w₂, v, -, -, hmem⟩ := hA4 0 [0, 0] hreach hne hmtr 1 hex
  have h10 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hmem
  rw [Set.mem_singleton_iff] at h10
  exact absurd h10 (by decide)

/-- Nonlocal A2 witness: `beta`/`alpha` diamond with `gamma` disabled by `alpha`. -/
def a2LTS : LTS (Fin 4) (Fin 3) :=
  ⟨fun s a t =>
    (s = 0 ∧ a = 1 ∧ t = 1) ∨
    (s = 0 ∧ a = 0 ∧ t = 3) ∨
    (s = 1 ∧ a = 2 ∧ t = 2) ∨
    (s = 1 ∧ a = 0 ∧ t = 3) ∨
    (s = 2 ∧ a = 1 ∧ t = 2) ∨
    (s = 3 ∧ a = 1 ∧ t = 3)⟩

/-- Characterization of the witness transitions. -/
theorem a2Tr_iff (s : Fin 4) (a : Fin 3) (t : Fin 4) :
    a2LTS.Tr s a t ↔
    (s = 0 ∧ a = 1 ∧ t = 1) ∨
    (s = 0 ∧ a = 0 ∧ t = 3) ∨
    (s = 1 ∧ a = 2 ∧ t = 2) ∨
    (s = 1 ∧ a = 0 ∧ t = 3) ∨
    (s = 2 ∧ a = 1 ∧ t = 2) ∨
    (s = 3 ∧ a = 1 ∧ t = 3) :=
  Iff.rfl

theorem a2_0_beta_1 : a2LTS.Tr 0 1 1 :=
  (a2Tr_iff _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)

theorem a2_0_alpha_3 : a2LTS.Tr 0 0 3 :=
  (a2Tr_iff _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem a2_1_gamma_2 : a2LTS.Tr 1 2 2 :=
  (a2Tr_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

theorem a2_1_alpha_3 : a2LTS.Tr 1 0 3 :=
  (a2Tr_iff _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))

theorem a2_2_beta_2 : a2LTS.Tr 2 1 2 :=
  (a2Tr_iff _ _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))

theorem a2_3_beta_3 : a2LTS.Tr 3 1 3 :=
  (a2Tr_iff _ _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))

/-- The witness system is deterministic. -/
theorem a2_det : a2LTS.Deterministic := by
  constructor
  intro s a s₁ s₂ h₁ h₂
  rw [a2Tr_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp at h₂ <;> exact h₂.symm

/-- The witness system has no terminal states. -/
theorem a2_terminal_free : ∀ s, ∃ a t, a2LTS.Tr s a t := by
  intro s
  rcases fin4_cases s with rfl | rfl | rfl | rfl
  · exact ⟨1, 1, a2_0_beta_1⟩
  · exact ⟨2, 2, a2_1_gamma_2⟩
  · exact ⟨1, 2, a2_2_beta_2⟩
  · exact ⟨1, 3, a2_3_beta_3⟩

/-- The nonlocal-A2 witness system with constant empty observation. -/
def a2System : AmpleSystem (Fin 4) (Fin 3) (Fin 1) where
  lts := a2LTS
  det := a2_det
  Init := {0}
  L := fun _ => ∅
  terminal_free := a2_terminal_free

/-- Characterization of the witness system transitions. -/
theorem a2System_tr_iff (s : Fin 4) (a : Fin 3) (t : Fin 4) :
    a2System.lts.Tr s a t ↔
    (s = 0 ∧ a = 1 ∧ t = 1) ∨
    (s = 0 ∧ a = 0 ∧ t = 3) ∨
    (s = 1 ∧ a = 2 ∧ t = 2) ∨
    (s = 1 ∧ a = 0 ∧ t = 3) ∨
    (s = 2 ∧ a = 1 ∧ t = 2) ∨
    (s = 3 ∧ a = 1 ∧ t = 3) :=
  Iff.rfl

/-- `beta` is independent of `alpha` in the witness system. -/
theorem a2_beta_independent : Independent a2System.lts 1 0 := by
  intro s sa sb ha hb
  rcases fin4_cases s with rfl | rfl | rfl | rfl
  · simp [a2System_tr_iff] at ha hb
    subst ha
    subst hb
    exact ⟨3, a2_1_alpha_3, a2_3_beta_3⟩
  · simp [a2System_tr_iff] at ha
  · simp [a2System_tr_iff] at hb
  · simp [a2System_tr_iff] at hb

/-- `gamma` is dependent on `alpha`: `alpha` disables `gamma` at state `1`. -/
theorem a2_gamma_dependent : ¬ Independent a2System.lts 2 0 := by
  intro h
  obtain ⟨u, -, hu2⟩ := h a2_1_gamma_2 a2_1_alpha_3
  simp [a2System_tr_iff] at hu2

/-- The local independence check at `0` accepts every non-`alpha` action. -/
theorem a2_local_check : ∀ c, a2System.lts.HasOutLabel 0 c → c ≠ 0 →
    Independent a2System.lts c 0 := by
  intro c hc hne
  obtain ⟨s', hc⟩ := hc
  simp [a2System_tr_iff] at hc
  rcases hc with ⟨rfl, -⟩ | ⟨hc0, -⟩
  · intro x y₁ y₂ h₁ h₂; exact a2_beta_independent h₁ h₂
  · intro x y₁ y₂ h₁ h₂; exact absurd hc0 hne

/-- The witness selection fails A2 on the word `[beta, gamma]`. -/
theorem a2_not_condA2 : ¬ a2System.CondA2 (fun _ => {0}) := by
  intro hA2
  have hreach : a2System.ReducedReachable (fun _ => {0}) 0 :=
    a2System.reducedReachable_initial _ rfl
  have hmtr : a2System.lts.MTr 0 [1, 2] 2 :=
    MTr.stepL a2_0_beta_1 (MTr.stepL a2_1_gamma_2 MTr.refl)
  have havoid : ∀ a ∈ ([1, 2] : List (Fin 3)),
      a ∉ (fun _ => ({0} : Set (Fin 3))) 0 := by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> decide
  have hmem2 : (2 : Fin 3) ∈ [1, 2] := by simp
  have hmem0 : (0 : Fin 3) ∈ (fun _ => ({0} : Set (Fin 3))) 0 := by simp
  have hindep : Independent a2System.lts 2 0 := hA2 0 hreach [1, 2] 2 hmtr havoid 2 hmem2 0 hmem0
  exact a2_gamma_dependent hindep

#print axioms toggleTr_iff
#print axioms toggleSystem_tr_iff
#print axioms toggle_mem_outgoing
#print axioms toggle_outgoing
#print axioms toggle_univ
#print axioms toggle_independent
#print axioms toggle_commute
#print axioms toggle_stutter_a
#print axioms toggle_reducedReachable_all
#print axioms toggle_A1
#print axioms toggle_A3
#print axioms toggle_pruned_edge
#print axioms fin2_cases
#print axioms fin4_cases
#print axioms toggle_A2
#print axioms toggle_A4
#print axioms toggle_ampleConditions
#print axioms toggle_pruned_edge'
#print axioms obsX_not_A3
#print axioms alwaysA_not_A4
#print axioms cycle2Tr_iff
#print axioms cycle2_fwd
#print axioms cycle2_back
#print axioms cycle2_loop
#print axioms cycle2_det
#print axioms cycle2_terminal_free
#print axioms cycle2System_tr_iff
#print axioms cycle2_one_enabled_zero
#print axioms cycle2_one_not_enabled_one
#print axioms cycle2_not_A4
#print axioms a2Tr_iff
#print axioms a2_0_beta_1
#print axioms a2_0_alpha_3
#print axioms a2_1_gamma_2
#print axioms a2_1_alpha_3
#print axioms a2_2_beta_2
#print axioms a2_3_beta_3
#print axioms a2_det
#print axioms a2_terminal_free
#print axioms a2System_tr_iff
#print axioms a2_beta_independent
#print axioms a2_gamma_dependent
#print axioms a2_local_check
#print axioms a2_not_condA2

end Cslib.LTS.AmpleSetTests
