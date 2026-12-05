/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TransparentAntiCoordination
import Mathlib.Tactic.NormNum

/-! Tests for `Domains.Biology.Dynamics.TransparentAntiCoordination`:

* **Hawk–Dove and Leader payoffs** (the source's Proposition 8): for the Hawk–Dove payoffs
  `(S, P, T, R) = (4, 2, 1, 0)` at `p₁₂ = p₂₁ = 1/10`, both asymmetric pure pairs are Nash
  equilibria and both insisting blindly is not; for the Leader payoffs `(S, T, P, R) =
  (4, 3, 2, 1)` at `p₁₂ = 0`, `p₂₁ = 1/2`, player 1 accommodating blindly against player 2
  insisting blindly is one;
* **equilibria outside the classified strategies**: for `(S, T, R, P) = (4, 3, 2, 1)` and
  `p₁₂ = p₂₁ = 1/4`, the pair `((1; 0; 0), (1; 0; 0))` is a Nash equilibrium, computed from the
  definitions, while `((1; 0; 1), (1; 0; 1))` is not; at the endpoint `p₁₂ = 0`, `p₂₁ = 1`, the
  pair `((0; 0; 1), (0; 1; 1))`, in which player 1 accommodates, is a Nash equilibrium, computed
  from the definitions;
* **the example at `p = 1/3`**: for `(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = 1/3`, player 1
  accommodating blindly against player 2 insisting blindly is a Nash equilibrium, condition (5)
  holding with equality, so both insisting blindly is not the only one there;
* **the simultaneous game**: for `(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = 0`, the mixed
  equilibrium has both players insisting blindly with probability `3/4`. -/

namespace DomainsTest.Biology.Dynamics.TransparentAntiCoordination

open MathlibExt.GameTheory Domains.Biology.Dynamics.TransparentGame
  Domains.Biology.Dynamics.TransparentAntiCoordination

/- The equilibrium statements of `nash_equilibria_and_dominance` and `isNash_insist_insist_iff`
for the Hawk–Dove payoffs `(S, P, T, R) = (4, 2, 1, 0)` at `p₁₂ = p₂₁ = 1/10`. -/
theorem hawkDove_isNash_tenth :
    (game 0 4 1 2 (1 / 10) (1 / 10)).IsNash ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩] ∧
      (game 0 4 1 2 (1 / 10) (1 / 10)).IsNash ![⟨1, 0, 1⟩, ⟨0, 0, 1⟩] ∧
      ¬ (game 0 4 1 2 (1 / 10) (1 / 10)).IsNash ![⟨1, 0, 1⟩, ⟨1, 0, 1⟩] := by
  have h := (nash_equilibria_and_dominance (R := 0) (S := 4) (T := 1) (P := 2) (by norm_num)
    (by norm_num) (by norm_num)).2.1 (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨h.1.mpr (by norm_num), h.2.1.mpr (by norm_num), fun h11 => ?_⟩
  have := (isNash_insist_insist_iff (R := 0) (S := 4) (T := 1) (P := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).mp h11
  norm_num at this

/- The Leader payoffs `(S, T, P, R) = (4, 3, 2, 1)` at `p₁₂ = 0`, `p₂₁ = 1/2`. -/
theorem leader_isNash_accommodate_insist :
    (game 1 4 3 2 0 (1 / 2)).IsNash ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩] :=
  ((nash_equilibria_and_dominance (R := 1) (S := 4) (T := 3) (P := 2) (by norm_num)
    (by norm_num) (by norm_num)).2.1 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num)).1.mpr (by norm_num)

/- Insisting blindly and accommodating after seeing either action is a Nash equilibrium for
`(S, T, R, P) = (4, 3, 2, 1)` at `p₁₂ = p₂₁ = 1/4`: against it, a strategy `t` earns
`5/2 + t₁/4 - t₂/4`. -/
theorem isNash_insist_accommodate_always_quarter :
    (game 2 4 3 1 (1 / 4) (1 / 4)).IsNash ![⟨1, 0, 0⟩, ⟨1, 0, 0⟩] := by
  have key : ∀ t : Strategy, expectedPayoff 2 4 3 1 (1 / 4) (1 / 4) t ⟨1, 0, 0⟩ ≤
      expectedPayoff 2 4 3 1 (1 / 4) (1 / 4) ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ := by
    intro t
    have h1 := unitInterval.le_one t.s₁
    have h2 := unitInterval.nonneg t.s₂
    simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
    linarith
  rw [game_isNash_iff]
  exact ⟨key, key⟩

/- For the same payoffs and visibilities, both insisting blindly is no Nash equilibrium, as
condition (6) holds strictly. -/
theorem not_isNash_insist_insist_quarter :
    ¬ (game 2 4 3 1 (1 / 4) (1 / 4)).IsNash ![⟨1, 0, 1⟩, ⟨1, 0, 1⟩] := by
  intro h
  have := (isNash_insist_insist_iff (R := 2) (S := 4) (T := 3) (P := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).mp h
  norm_num at this

/- At the endpoint `p₁₂ = 0`, `p₂₁ = 1`, for `(S, T, R, P) = (4, 3, 2, 1)`: player 1 accommodating
blindly and player 2 insisting after seeing either action is a Nash equilibrium. Against
`(0; 1; 1)` a strategy `t` of player 1 earns `3 - t₁`, and against `(0; 0; 1)` a strategy `t` of
player 2 earns `1 + 3 t₃`. -/
theorem isNash_endpoint_accommodate_insist :
    (game 2 4 3 1 0 1).IsNash ![⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by
  rw [game_isNash_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h1 := unitInterval.nonneg t.s₁
    simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
    linarith
  · have h3 := unitInterval.le_one t.s₃
    simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
    linarith

/- For `(S, T, R, P) = (4, 3, 2, 1)` at `p₁₂ = p₂₁ = 1/3`, condition (5) holds with equality and
player 1 accommodating blindly against player 2 insisting blindly is a Nash equilibrium. -/
theorem isNash_accommodate_insist_third :
    (game 2 4 3 1 (1 / 3) (1 / 3)).IsNash ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩] :=
  ((nash_equilibria_and_dominance (R := 2) (S := 4) (T := 3) (P := 1) (by norm_num)
    (by norm_num) (by norm_num)).2.1 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    le_rfl).1.mpr (by norm_num)

/- For `(S, T, R, P) = (4, 3, 2, 1)` at `p₁₂ = p₂₁ = 0`, the mixed equilibrium of the main
theorem has both players insisting blindly with probability `3/4`. -/
theorem exists_isNash_mixed_simultaneous :
    ∃ x y : unitInterval, (x : ℝ) = 3 / 4 ∧ (y : ℝ) = 3 / 4 ∧
      (game 2 4 3 1 0 0).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] := by
  obtain ⟨x, y, hx, hy, h⟩ := ((nash_equilibria_and_dominance (R := 2) (S := 4) (T := 3) (P := 1)
    (by norm_num) (by norm_num) (by norm_num)).2.1 0 0 le_rfl le_rfl (by norm_num)
    le_rfl).2.2.2.2 (by norm_num)
  exact ⟨x, y, by rw [hx]; norm_num, by rw [hy]; norm_num, h⟩

end DomainsTest.Biology.Dynamics.TransparentAntiCoordination
