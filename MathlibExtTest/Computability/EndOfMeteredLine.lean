/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.EndOfMeteredLine
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open MathlibExt.Computability.EndOfTheLine MathlibExt.Computability.EndOfMeteredLine

namespace MathlibExtTest.Computability.EndOfMeteredLine

/-- The all-zero `2`-bit string. -/
def z : Fin 2 → Fin 2 := ![0, 0]
/-- The `2`-bit string `10`. -/
def a : Fin 2 → Fin 2 := ![1, 0]
/-- The `2`-bit string `01`. -/
def b : Fin 2 → Fin 2 := ![0, 1]
/-- The `2`-bit string `11`. -/
def c : Fin 2 → Fin 2 := ![1, 1]

/-- Successor along the line `z → a → b → c`, with `c` mapped to itself. -/
def S (x : Fin 2 → Fin 2) : Fin 2 → Fin 2 :=
  if x = z then a else if x = a then b else c

/-- Predecessor along the line `z → a → b → c`, with `z` mapped to itself. -/
def P (x : Fin 2 → Fin 2) : Fin 2 → Fin 2 :=
  if x = c then b else if x = b then a else z

/-- A meter with the given values at `z`, `a`, `b` and `c`. -/
def meter (vz va vb vc : Fin 5) (x : Fin 2 → Fin 2) : Fin (2 ^ 2 + 1) :=
  if x = z then vz else if x = a then va else if x = b then vb else vc

/-- The instance with the line `z → a → b → c` and the given meter values; `vz` is `1`. -/
def inst (va vb vc : Fin 5) : Instance 2 where
  S := S
  P := P
  V := meter 1 va vb vc
  P_zero := by decide
  S_zero := by decide
  V_zero := by
    have h : (0 : Fin 2 → Fin 2) = z := by decide
    simp [meter, h]

/-- The honest odometer `1, 2, 3, 4`. -/
abbrev good : Instance 2 := inst 2 3 4

/-- With the honest odometer the only solution is the end of the line `c`, which is a sink of the
END-OF-THE-LINE graph. -/
example : good.IsSolution c ∧ ¬ good.IsSolution z ∧ ¬ good.IsSolution a ∧
    ¬ good.IsSolution b := by decide

example : ∀ y, ¬ Adj good.S good.P c y := forall_not_adj_iff.mpr (by decide)

/-- A second string claiming meter value `1` is a solution through the second clause alone. -/
example : (inst 2 1 4).IsSolution b ∧ (∀ y, Adj S P b y ↔ y = c) ∧ (meter 1 2 1 4 b).val = 1 := by
  decide

/-- A forward miscount at the start `z`: `V a - V z = 2`. The start is never an END-OF-THE-LINE
solution here and claims meter value `1` only as the start, so the miscount clause decides. -/
example : (inst 3 4 4).IsSolution z ∧ ¬ good.IsSolution z := by decide

/-- A backward miscount at `b`: `V b - V a = 3` while `V c - V b = 1`, and `b` is neither an
END-OF-THE-LINE solution nor a second start. -/
example : (inst 0 3 4).IsSolution b ∧ P (S b) = b ∧ S (P b) = b ∧
    (meter 1 0 3 4 c).val - (meter 1 0 3 4 b).val = 1 := by decide

/-- A meter that drops below the start, `V a = 0`, is a forward miscount at `z`. -/
example : (inst 0 3 4).IsSolution z := by decide

/-- Totality applied to the honest instance. -/
example : ∃ x, good.IsSolution x := good.exists_isSolution

end MathlibExtTest.Computability.EndOfMeteredLine
