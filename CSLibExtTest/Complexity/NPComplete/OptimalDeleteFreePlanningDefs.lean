/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : OptimalDeleteFreePlanningInstance) :
    optimalDeleteFreePlanningDec (bitEncode i) = true ↔
      OptimalDeleteFreePlanningFeasible i := by
  simp [optimalDeleteFreePlanningDec, bitDecode_bitEncode]

/-- One action `∅ → {1}`, initial state `∅`, goal `{1}`, bound `1`. -/
private abbrev one : OptimalDeleteFreePlanningInstance := ([([], [1])], [], [1], 1)

/-- One action `{0} → {1}`, initial state `∅`, goal `{1}`, bound `1`. -/
private abbrev blocked : OptimalDeleteFreePlanningInstance := ([([0], [1])], [], [1], 1)

/-- The one action reaches the goal. -/
private theorem one_feasible : OptimalDeleteFreePlanningFeasible one :=
  ⟨[⟨0, by decide⟩], le_rfl, {1}, by decide, by decide⟩

/-- The action of `blocked` needs `0`, which no action adds, so only the empty plan applies, and
it misses the goal. -/
private theorem blocked_not_feasible : ¬ OptimalDeleteFreePlanningFeasible blocked := by
  rintro ⟨p, hp, S, hS, hG⟩
  match p, hp with
  | [], _ =>
    simp only [result, Option.some.injEq] at hS
    subst hS
    simp at hG
  | [a], _ =>
    obtain ⟨a, ha⟩ := a
    obtain rfl : a = 0 := by change a < 1 at ha; omega
    simp [result, applyAction] at hS
  | _ :: _ :: _, hp => simp at hp

/-- The decision problem accepts `one`: the instance has no well-formedness condition. -/
example : optimalDeleteFreePlanningDec (bitEncode one) = true :=
  (dec_bitEncode _).2 one_feasible

/-- It rejects `blocked`, whose only action is never applicable. -/
example : optimalDeleteFreePlanningDec (bitEncode blocked) = false := by
  simp [optimalDeleteFreePlanningDec, bitDecode_bitEncode, blocked_not_feasible]

/-- A goal already in the initial state is met by the empty plan, even with bound `0`. -/
example : optimalDeleteFreePlanningDec
    (bitEncode (([], [1], [1], 0) : OptimalDeleteFreePlanningInstance)) = true :=
  (dec_bitEncode _).2 ⟨[], le_rfl, {1}, by decide, by decide⟩

/-- With bound `0` the goal `{1}` is out of reach even though one action reaches it. -/
example : optimalDeleteFreePlanningDec
    (bitEncode (([([], [1])], [], [1], 0) : OptimalDeleteFreePlanningInstance)) = false := by
  have h : ¬ OptimalDeleteFreePlanningFeasible
      (([([], [1])], [], [1], 0) : OptimalDeleteFreePlanningInstance) := by
    rintro ⟨p, hp, S, hS, hG⟩
    match p, hp with
    | [], _ =>
      simp only [result, Option.some.injEq] at hS
      subst hS
      simp at hG
  simp [optimalDeleteFreePlanningDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimalDeleteFreePlanningDec [true] = false := by
  have h : bitDecode (α := OptimalDeleteFreePlanningInstance) [true] = none := rfl
  simp [optimalDeleteFreePlanningDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
