/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.TwoWayNA.ParikhEncoding

/-! # Cut visits, signed outputs and terminal tests -/

namespace Cslib.Automata.TwoWayParikh.Test

open Machine

private def enter : Edge := ⟨0, .left, 1, 0⟩
private def back : Edge := ⟨1, .left, 2, 1⟩
private def again : Edge := ⟨2, .left, 2, 1⟩
private def stop : Edge := ⟨2, .right, 3, 1⟩

-- On the empty input the control crosses the left delimiter right, left, right, then
-- crosses the right delimiter to halt. The final formula is unsatisfiable.
private def bounce : Machine := {
  alphabet := 1
  states := [⟨true, true, false, false⟩, ⟨false, false, false, false⟩,
    ⟨true, false, false, false⟩, ⟨true, false, true, true⟩]
  dimension := 1
  weights := [[-5], [1]]
  edges := [enter, back, again, stop]
  witnesses := 0
  test := .le .one .zero }

private def route : Route := ⟨0, [(enter, 1), (back, 0), (again, 1), (stop, 2)]⟩

-- All entries of this witness satisfy the finite-presentation and delimiter requirements.
example : bounce.Valid := by
  simp [Machine.Valid, bounce, enter, back, again, stop, Formula.Scoped, Term.Scoped]

private theorem control : bounce.ControlAccepts [] route := by
  refine ⟨by simp, ⟨⟨true, true, false, false⟩, rfl, rfl⟩, ?_, Or.inr rfl,
    ⟨⟨true, false, true, true⟩, rfl, rfl⟩⟩
  refine ⟨⟨by decide, rfl, _, rfl, rfl, rfl⟩, ⟨by decide, rfl, _, rfl, rfl, rfl⟩,
    ⟨by decide, rfl, _, rfl, rfl, rfl⟩, ⟨by decide, rfl, _, rfl, rfl, rfl⟩, trivial⟩

example : bounce.value route ⟨0, by decide⟩ = -2 := by decide

-- If visits were counted only on Parikh-accepting paths, this empty-language machine would
-- vacuously meet every bound. In fact its accepting control revisits cut zero.
example : (∀ w, ¬ bounce.Accepts w) ∧ ¬ bounce.KVisit 1 := by
  constructor
  · rintro w ⟨r, _, z, hz⟩
    exact (by decide : ¬ (1 : ℤ) ≤ 0) hz
  · intro h
    exact (by decide : ¬ route.cuts.count 0 ≤ 1) (h [] route control 0)

-- This nonempty route on ε visits both endpoints and reads both markers.
example : route.cuts = [0, 1, 0, 1, 2] := rfl

-- Existential witnesses range over integers, not naturals: -1 is a valid witness below zero.
example : ({ bounce with witnesses := 1, test := .le (.add (.var 1) .one) .zero } :
    Machine).Accepts [] := by
  refine ⟨route, control, fun _ => -1, ?_⟩
  change (-1 : ℤ) + 1 ≤ 0
  decide

-- Negative coordinates and positive coordinates are distinguished by their bit strings.
example : bounce.encode ≠ ({bounce with weights := [[5], [1]]} : Machine).encode := by decide

-- A zero-step run remains at the initial cut even on a nonempty underlying word. Its
-- unique state can already be final, and the terminal constraint sees the zero vector.
private def initialFinal : Machine := {
  alphabet := 1
  states := [⟨true, true, true, true⟩]
  dimension := 1
  weights := []
  edges := []
  witnesses := 0
  test := .le .zero .zero }

private def noSteps : Route := ⟨0, []⟩

example : initialFinal.Valid := by
  simp [Machine.Valid, initialFinal, Formula.Scoped, Term.Scoped]

example : noSteps.cuts = [0] ∧ initialFinal.value noSteps = 0 := ⟨rfl, rfl⟩

example (w : List ℕ) : initialFinal.Accepts w ↔ ∀ a ∈ w, a < 1 := by
  constructor
  · rintro ⟨r, control, _⟩
    exact control.1
  · intro legal
    refine ⟨noSteps, ?_, fun _ => 0, ?_⟩
    · exact ⟨legal, ⟨⟨true, true, true, true⟩, rfl, rfl⟩, trivial, Or.inl rfl,
        ⟨⟨true, true, true, true⟩, rfl, rfl⟩⟩
    · exact le_refl (0 : ℤ)

example : ¬ initialFinal.Accepts [1] := by
  rintro ⟨r, control, _⟩
  exact (by decide : ¬ 1 < 1) (control.1 1 (List.Mem.head _))

example (w : List ℕ) : ¬ ({initialFinal with test := .le .one .zero} : Machine).Accepts w := by
  rintro ⟨r, _, z, hz⟩
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hz

end Cslib.Automata.TwoWayParikh.Test
