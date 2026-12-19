/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.SafraDeterminization

/-!
# Tests for Safra–Piterman determinization
-/

open Cslib Cslib.Automata.NA Cslib.Automata.ωAcceptor
open Cslib.SafraDeterminizationWanted Filter

/-- The automaton can guess that it has seen the last zero, then accepts only ones. -/
private def eventuallyOnes : Buchi (Fin 2) (Fin 2) where
  start := {0}
  accept := {1}
  Tr q b r := (q = 0 ∧ r = 0) ∨ (b = 1 ∧ r = 1)

private theorem acceptsOnes : ωSequence.const (1 : Fin 2) ∈ language eventuallyOnes := by
  change ∃ ss : ωSequence (Fin 2), eventuallyOnes.Run _ ss ∧
    ∃ᶠ t in atTop, ss t ∈ eventuallyOnes.accept
  let ss : ωSequence (Fin 2) := ⟨fun t => if t = 0 then 0 else 1⟩
  refine ⟨ss, ⟨by simp [ss, eventuallyOnes], fun t => ?_⟩, ?_⟩
  · exact Or.inr ⟨rfl, by simp [ss]⟩
  · exact ((eventually_ge_atTop 1).mono fun t ht => by
      simp [ss, eventuallyOnes, show t ≠ 0 by omega]).frequently

private theorem rejectsZeros : ωSequence.const (0 : Fin 2) ∉ language eventuallyOnes := by
  change ¬ ∃ ss : ωSequence (Fin 2), eventuallyOnes.Run _ ss ∧
    ∃ᶠ t in atTop, ss t ∈ eventuallyOnes.accept
  rintro ⟨ss, hr, hf⟩
  obtain ⟨t, ht, ha⟩ := frequently_atTop.mp hf 1
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hz : ss (u + 1) = 0 := by
    rcases hr.trans u with h | h
    · exact h.2
    · exact (by decide : (0 : Fin 2) ≠ 1) h.1 |>.elim
  simp [eventuallyOnes, hz] at ha

example :
    ∃ c m : ℕ, m ≤ 2 ^ (c * 2 * (Nat.log2 (2 + 1) + 1)) ∧
      ∃ d : DetParity (Fin m) (Fin 2),
        ωSequence.const (1 : Fin 2) ∈ d.language ∧
          ωSequence.const (0 : Fin 2) ∉ d.language := by
  obtain ⟨c, hc⟩ := safra_piterman_wanted
  obtain ⟨m, hm, d, hd⟩ := hc 2 2 eventuallyOnes
  exact ⟨c, m, hm, d, by rw [hd]; exact ⟨acceptsOnes, rejectsZeros⟩⟩

example (a : Buchi (Fin 0) (Fin 2)) :
    ∃ d : DetParity (Fin 1) (Fin 2), d.language = language a := by
  obtain ⟨c, hc⟩ := safra_piterman_wanted
  obtain ⟨m, hm, d, hd⟩ := hc 0 2 a
  have hle : m ≤ 1 := by simpa using hm
  have hpos := d.start.isLt
  have he : m = 1 := by omega
  subst m
  exact ⟨d, hd⟩
