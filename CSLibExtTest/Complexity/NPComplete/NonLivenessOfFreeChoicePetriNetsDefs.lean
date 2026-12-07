/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonLivenessOfFreeChoicePetriNetsDefs

namespace MetaMathlibExt.Complexity.NPComplete.NonLivenessOfFreeChoicePetriNets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NonLivenessOfFreeChoicePetriNetsInstance) :
    nonLivenessOfFreeChoicePetriNetsDec (bitEncode i) = true ↔ WellFormed i ∧ NonLivenessOfFreeChoicePetriNetsFeasible i := by
  simp [nonLivenessOfFreeChoicePetriNetsDec, bitDecode_bitEncode]

/-- The transition that takes a token from place `0` and puts nothing back. -/
private abbrev drain : Transition := ([true], [false])

/-- The transition that takes a token from place `0` and puts it back. -/
private abbrev loop : Transition := ([true], [true])

/-- A transition taking from place `0` is enabled exactly when place `0` holds a token. -/
private theorem enabled_iff (M : ℕ → ℕ) (b : List Bool) : Enabled M ([true], b) ↔ 1 ≤ M 0 := by
  refine ⟨fun h => h 0 rfl, fun h j hj => ?_⟩
  rcases j with _ | j
  · exact h
  · simp at hj

/-- With no token, `drain` never fires: the net is not live. -/
private theorem dead_feasible (T : List Transition) (hT : ∀ x ∈ T, x = drain) (hd : drain ∈ T) :
    NonLivenessOfFreeChoicePetriNetsFeasible (1, [0], T) := by
  refine ⟨drain, hd, [], by simp, trivial, fun τ hτ h => ?_⟩
  cases τ with
  | nil => exact absurd ((enabled_iff _ _).1 h.1) (by simp)
  | cons x τ =>
    rw [hT x (hτ x (by simp))] at h
    exact absurd ((enabled_iff _ _).1 h.1) (by simp)

/-- `loop` keeps the token on place `0`, so firing it leaves the marking unchanged. -/
private theorem fire_loop (M : ℕ → ℕ) (h : 1 ≤ M 0) : fire M loop = M := by
  funext j
  rcases j with _ | j
  · simp [fire]
    omega
  · simp [fire]

/-- From a marking with a token, any number of `loop`s followed by `loop` can fire. -/
private theorem loop_firable (M : ℕ → ℕ) (h : 1 ≤ M 0) (σ : List Transition)
    (hσ : ∀ x ∈ σ, x = loop) : Firable M (σ ++ [loop]) := by
  induction σ with
  | nil => exact ⟨(enabled_iff _ _).2 h, trivial⟩
  | cons x σ ih =>
    rw [hσ x (by simp)]
    exact ⟨(enabled_iff _ _).2 h, by rw [fire_loop M h]; exact ih fun y hy => hσ y (by simp [hy])⟩

/-- With one token and `loop`, every reachable sequence extends by `loop`: the net is live. -/
private theorem live_not_feasible :
    ¬ NonLivenessOfFreeChoicePetriNetsFeasible (1, [1], [loop]) := by
  rintro ⟨t, ht, σ, hσ, -, hno⟩
  simp only [List.mem_singleton] at ht
  subst ht
  exact hno [] (by simp) (by
    rw [List.append_nil]
    exact loop_firable _ (by simp) σ fun x hx => by simpa using hσ x hx)

/-- The decision problem accepts the dead net: no token and `drain`. -/
example : nonLivenessOfFreeChoicePetriNetsDec (bitEncode ((1, [0], [drain]) :
    NonLivenessOfFreeChoicePetriNetsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide,
    dead_feasible _ (fun x hx => by simpa using hx) (by simp)⟩

/-- It rejects the live net: one token and `loop`, a well-formed instance. -/
example : WellFormed ((1, [1], [loop]) : NonLivenessOfFreeChoicePetriNetsInstance) ∧
    nonLivenessOfFreeChoicePetriNetsDec
      (bitEncode ((1, [1], [loop]) : NonLivenessOfFreeChoicePetriNetsInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [nonLivenessOfFreeChoicePetriNetsDec, bitDecode_bitEncode, live_not_feasible]⟩

/-- It rejects the dead net with `drain` listed twice: it is still not live, and only the
requirement of distinct transitions rejects it. -/
example : NonLivenessOfFreeChoicePetriNetsFeasible (1, [0], [drain, drain]) ∧
    nonLivenessOfFreeChoicePetriNetsDec (bitEncode ((1, [0], [drain, drain]) :
      NonLivenessOfFreeChoicePetriNetsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [0], [drain, drain]) : NonLivenessOfFreeChoicePetriNetsInstance) :=
    by unfold WellFormed; decide
  exact ⟨dead_feasible _ (fun x hx => by simp at hx; exact hx) (by simp), by
    simp [nonLivenessOfFreeChoicePetriNetsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the initial marking has the wrong length. -/
example : ¬ WellFormed ((1, [0, 0], [drain]) : NonLivenessOfFreeChoicePetriNetsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonLivenessOfFreeChoicePetriNetsDec [true] = false := by
  have h : bitDecode (α := NonLivenessOfFreeChoicePetriNetsInstance) [true] = none := rfl
  simp [nonLivenessOfFreeChoicePetriNetsDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonLivenessOfFreeChoicePetriNets
