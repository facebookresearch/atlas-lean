/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.ParitySeparator
import Mathlib.Tactic.FinCases

/-! # Tests for parity separators and safety automata -/

open Cslib Cslib.Automata Cslib.ωSequence Filter

private def evenOnly : NA.Safety Unit (Fin 2) where
  toNA := { Tr := fun _ p _ => p = 1, start := Set.univ }
  reject := ∅

private theorem evenWord_of_all_two {w : ωSequence (Fin 2)} (h : ∀ i, w i = 1) :
    ParityGraph.IsEvenWord w := by
  have hp (i : ℕ) : w.map ParityGraph.priority i = 2 := by
    simp only [get_map, h]
    decide
  refine ⟨2, by decide, Frequently.of_forall hp, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := ha.exists
  exact (hi.symm.trans (hp i)).le

/-- The constant priority-two acceptor separates one-vertex graphs with two priorities. -/
example : IsParitySeparator evenOnly 1 := by
  constructor
  · intro G v hv w hw
    obtain ⟨ss, hss, hrun⟩ := hw
    have hs (i : ℕ) : ss i = v := Subsingleton.elim _ _
    refine ⟨.const (), ⟨Set.mem_univ _, fun i => ?_⟩, fun i => Set.notMem_empty _⟩
    change w i = 1
    generalize hw : w i = p
    fin_cases p
    · exfalso
      have ht := hrun i
      rw [hs, hs, hw] at ht
      have hc : G.MTr v [0] v := .stepL ht .refl
      have h := (G.satisfiesParityFrom_iff_allReachableClosedWalksEven v).1 hv
        v [] [0] .refl hc 0 (by simp) (by simp)
      exact (by decide : ¬ Even (ParityGraph.priority (0 : Fin 2))) h
    · rfl
  · intro w ha
    obtain ⟨ss, he, _⟩ := ha
    exact evenWord_of_all_two fun i => he.trans i

private def transientOdd : ParityGraph Bool 3 where
  Tr s p t := t = true ∧ ((s = false ∧ p = 2) ∨ (s = true ∧ p = 1))

private def transientStates : ωSequence Bool := ⟨fun i => decide (i ≠ 0)⟩
private def transientWord : ωSequence (Fin 3) := (2 : Fin 3) ::ω .const 1

/-- An initial priority three does not override the infinitely recurring priority two. -/
example :
    transientWord ∈ transientOdd.pathLanguage false ∧ ParityGraph.IsEvenWord transientWord := by
  constructor
  · refine ⟨transientStates, rfl, fun i => ?_⟩
    cases i <;> simp [transientOdd, transientStates, transientWord, get_fun]
  · change ParityEven (transientWord.map ParityGraph.priority)
    have h : (transientWord.map ParityGraph.priority).drop 1 = .const 2 := by
      ext i
      simpa only [drop_map, get_map, get_drop, Nat.add_comm 1 i, transientWord, get_succ_cons,
        get_const] using (show ParityGraph.priority (1 : Fin 3) = 2 from rfl)
    apply (parityEven_drop_iff 1).1
    rw [h]
    refine ⟨2, by decide, Frequently.of_forall fun _ => rfl, ?_⟩
    intro a ha
    obtain ⟨i, hi⟩ := ha.exists
    exact hi.symm.le

private def unreachableOdd : ParityGraph Bool 1 where
  Tr s _ t := s = true ∧ t = true

/-- There is an odd loop on `true`, but no path from `false` reaches it. -/
example : unreachableOdd.SatisfiesParityFrom false := by
  intro w hw
  obtain ⟨ss, hss, hrun⟩ := hw
  have hh : ss 0 = true := (hrun 0).1
  rw [hss] at hh
  contradiction

/-- The odd self-loop itself fails parity, even though its `Fin 1` letter is stored as zero. -/
example : ¬ unreachableOdd.SatisfiesParityFrom true := by
  intro h
  have hc : unreachableOdd.MTr true [0] true := .stepL ⟨rfl, rfl⟩ .refl
  have he := (unreachableOdd.satisfiesParityFrom_iff_allReachableClosedWalksEven true).1 h
    true [] [0] .refl hc 0 (by simp) (by simp)
  exact (by decide : ¬ Even (ParityGraph.priority (0 : Fin 1))) he

private def choiceSafety : NA.Safety Bool Unit where
  toNA := { Tr := fun _ _ _ => True, start := Set.univ }
  reject := {true}

/-- A rejecting run does not preclude acceptance when a different infinite run is safe. -/
example : choiceSafety.toNA.Run (.const ()) (.const true) ∧
    ωAcceptor.Accepts choiceSafety (.const ()) := by
  refine ⟨⟨Set.mem_univ _, fun _ => trivial⟩, .const false, ⟨Set.mem_univ _, fun _ => trivial⟩, ?_⟩
  intro i
  change false ≠ true
  decide

private def onlyRejectedStart : NA.Safety Bool Unit where
  toNA := { Tr := fun _ _ t => t = false, start := {true} }
  reject := {true}

/-- Even a run that immediately leaves the rejecting start is rejected. -/
example : onlyRejectedStart.toNA.Run (.const ()) (true ::ω .const false) ∧
    ¬ ωAcceptor.Accepts onlyRejectedStart (.const ()) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro i
    exact get_succ_cons i (.const false) true
  · rintro ⟨ss, hr, hsafe⟩
    exact hsafe 0 hr.start
