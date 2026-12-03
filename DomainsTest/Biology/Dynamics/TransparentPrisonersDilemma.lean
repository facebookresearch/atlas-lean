/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TransparentPrisonersDilemma
import Mathlib.Tactic.NormNum

/-! Tests for `Domains.Biology.Dynamics.TransparentPrisonersDilemma`, for the Prisoner's
Dilemma `(T, R, P, S) = (5, 3, 1, 0)` unless said otherwise:

* **equilibria at the bound**: with `p = 1/2` the bound of condition (2) is `1/3`; the pair
  `((0; 1/3; 0), (0; 0; 0))` is a Nash equilibrium and `((0; 1/2; 0), (0; 0; 0))` is not, as
  `(0; 0; 0)` then gains by switching to `(1; 0; 0)`, computed from the definitions;
* **no evolutionarily stable defection**: `(0; 0; 0)` is not evolutionarily stable at `p = 1/4`;
* **the cases of Proposition 3, from the definitions**: for `(T, R, P, S) = (10, 3, 1, 0)`,
  `p = 1/2` and `x = 1/5`, condition (2) holds and condition (3) does not, and `(1; 0; 0)` and
  `(0; 1/5; 0)` are bistable and do not coexist; for `(5, 3, 1, 0)`, `p = 1/2` and `x = 2/5`,
  condition (3) holds and condition (2) does not, and the two coexist and are not bistable.
  These are the cases that the source's Proposition 3 exchanges;
* **unequal reaction times**: with `p₁₁ = 1/2`, cooperators and defectors are bistable when the
  cooperators see the defectors' choice with probability `3/4 > 5/8`, and are not when they
  see it with probability `3/5 < 5/8`, computed from the definitions. -/

namespace DomainsTest.Biology.Dynamics.TransparentPrisonersDilemma

open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
  Domains.Biology.Dynamics.TransparentGame Domains.Biology.Dynamics.TransparentPrisonersDilemma

/-- The probability `1/3`. -/
noncomputable def third : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The probability `1/5`. -/
noncomputable def fifth : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩

/-- The probability `2/5`. -/
noncomputable def twoFifths : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩

/-! ### Nash equilibria -/

/-- With `p = 1/2`, cooperating with probability `1/3` after seeing a cooperation, the bound of
condition (2), is still an equilibrium strategy. -/
example : (game 3 0 5 1 (1 / 2) (1 / 2)).IsNash ![⟨0, third, 0⟩, ⟨0, 0, 0⟩] :=
  (((nash_equilibria_and_invasion (R := 3) (S := 0) (T := 5) (P := 1) (by norm_num) (by norm_num)
    (by norm_num)).1 (1 / 2) (by norm_num) (by norm_num)).2.2.1 _).mpr
    ⟨third, 0, rfl, rfl, by norm_num [third], by norm_num⟩

/-- With `p = 1/2`, cooperating with probability `1/2` after seeing a cooperation exceeds the
bound `1/3`: the partner `(0; 0; 0)` gains by switching to `(1; 0; 0)`. -/
example : ¬ (game 3 0 5 1 (1 / 2) (1 / 2)).IsNash ![⟨0, half, 0⟩, ⟨0, 0, 0⟩] := by
  rw [game_isNash_iff]
  rintro ⟨-, h⟩
  have := h ⟨1, 0, 0⟩
  norm_num [expectedPayoff, half] at this

/-- The same, read off `game_isNash_iff_exists`. -/
example : ¬ (game 3 0 5 1 (1 / 2) (1 / 2)).IsNash ![⟨0, half, 0⟩, ⟨0, 0, 0⟩] := by
  intro h
  obtain ⟨x, y, h0, -, hx, -⟩ := (game_isNash_iff_exists (R := 3) (S := 0) (T := 5) (P := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _).mp h
  simp only [Matrix.cons_val_zero, Strategy.mk.injEq, true_and, and_true] at h0
  subst h0
  norm_num [half] at hx

/-- Unconditional defection is not evolutionarily stable. -/
example : ¬ IsEvolutionarilyStable (expectedPayoff 3 0 5 1 (1 / 4) (1 / 4)) ⟨0, 0, 0⟩ :=
  ((nash_equilibria_and_invasion (R := 3) (S := 0) (T := 5) (P := 1) (by norm_num) (by norm_num)
    (by norm_num)).1 (1 / 4) (by norm_num) (by norm_num)).2.2.2.2.1

/-! ### The cases of Proposition 3, from the definitions -/

/-- For `(T, R, P, S) = (10, 3, 1, 0)`, `p = 1/2` and `x = 1/5`: condition (2) holds, condition
(3) does not, and `(1; 0; 0)` and `(0; 1/5; 0)` are bistable, not coexisting. -/
example :
    ((fifth : ℝ) ≤ (1 - 1 / 2) / (1 / 2) * ((1 - 0) / (3 - 0)) ∧
      ¬ (fifth : ℝ) ≤ 1 / (1 / 2) - 2 + (1 - 0) / (10 - 3)) ∧
    Bistable (expectedPayoff 3 0 10 1 (1 / 2) (1 / 2)) ⟨1, 0, 0⟩ ⟨0, fifth, 0⟩ ∧
    ¬ Coexist (expectedPayoff 3 0 10 1 (1 / 2) (1 / 2)) ⟨1, 0, 0⟩ ⟨0, fifth, 0⟩ := by
  norm_num [Bistable, Coexist, expectedPayoff, fifth]

/-- For `(T, R, P, S) = (5, 3, 1, 0)`, `p = 1/2` and `x = 2/5`: condition (3) holds, condition
(2) does not, and `(1; 0; 0)` and `(0; 2/5; 0)` coexist, not bistable. -/
example :
    ((twoFifths : ℝ) ≤ 1 / (1 / 2) - 2 + (1 - 0) / (5 - 3) ∧
      ¬ (twoFifths : ℝ) ≤ (1 - 1 / 2) / (1 / 2) * ((1 - 0) / (3 - 0))) ∧
    Coexist (expectedPayoff 3 0 5 1 (1 / 2) (1 / 2)) ⟨1, 0, 0⟩ ⟨0, twoFifths, 0⟩ ∧
    ¬ Bistable (expectedPayoff 3 0 5 1 (1 / 2) (1 / 2)) ⟨1, 0, 0⟩ ⟨0, twoFifths, 0⟩ := by
  norm_num [Bistable, Coexist, expectedPayoff, twoFifths]

/-- The first case again, read off `bistable_cooperator_defector_iff`. -/
example : Bistable (expectedPayoff 3 0 10 1 (1 / 2) (1 / 2)) ⟨1, 0, 0⟩ ⟨0, fifth, 0⟩ :=
  (bistable_cooperator_defector_iff (R := 3) (S := 0) (T := 10) (P := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) fifth).mpr ⟨by norm_num [fifth], by norm_num [fifth]⟩

/-! ### Unequal reaction times -/

/-- Cooperators that see the defectors' choice with probability `3/4 > 5/8` resist them. -/
example :
    Bistable (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![1 / 2, 3 / 4], ![1 / 4, 1 / 2]]) 0 1 :=
  ((nash_equilibria_and_invasion (R := 3) (S := 0) (T := 5) (P := 1) (by norm_num) (by norm_num)
    (by norm_num)).2.2 (1 / 2) (3 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num)

/-- The same, from the definitions. -/
example :
    Bistable
      (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![1 / 2, 3 / 4], ![1 / 4, 1 / 2]]) 0 1 := by
  norm_num [Bistable, typePayoff, expectedPayoff]

/-- With `p₁₁ = 1/2`, cooperators that see the defectors' choice with probability `3/5 < 5/8`
do not resist them: the defectors earn `13/5` against cooperators, more than the `5/2` that
cooperators earn against each other. -/
example :
    ¬ Bistable
      (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![1 / 2, 3 / 5], ![1 / 4, 1 / 2]]) 0 1 := by
  norm_num [Bistable, typePayoff, expectedPayoff]

end DomainsTest.Biology.Dynamics.TransparentPrisonersDilemma
