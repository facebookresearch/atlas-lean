/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.VoltmeterLoading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete voltmeter loading tests

## i. Overview

The examples apply `WantedExt.Physics.voltmeter_loading` to the positive divider
with supply voltage `24`, divider resistances `250` and meter resistance `10`.
They check its current balance, reading, fractional loss and strict inequalities,
and verify an explicit solution of all the circuit's branch equations.

## ii. References

Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
[*Voltmeter Impact on Measured Circuit*][kuphaldt], “Voltage Divider Circuit” and
“Measured Voltage Divider”.

[kuphaldt]: https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/voltmeter-impact-measured-circuit/
-/

@[expose] public section

namespace PhyslibExtTest.Circuits.VoltmeterLoading

open PhyslibExt.Circuits.LinearMNAStamping PhyslibExt.Circuits.TheveninNortonPort

example (v : Fin 3 → ℝ) (vb iB : Fin 4 → ℝ)
    (hbranch : satisfiesBranchEquations
      !![0, -1, -1, -1; 1, 0, 0, 1; -1, 1, 1, 0] {0, 1, 2} ∅ ∅ {3}
      ![250, 250, 10, 0] 0 0 ![0, 0, 0, 24] 0 (fun _ => 0)
      (fun _ => v) (fun _ => vb) (fun _ => iB)) :
    (24 - v 2) / 250 = v 2 / 250 + v 2 / 10 ∧
      v 2 = 8 / 9 ∧ (12 - v 2) / 12 = 25 / 27 ∧ 0 < v 2 ∧ v 2 < 12 := by
  obtain ⟨_, _, hkcl, hloaded, _, herror, _, hpos, hlt⟩ :=
    WantedExt.Physics.voltmeter_loading 24 250 250 10 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) v vb iB hbranch
  norm_num [theveninVoltage, theveninResistance] at hloaded herror hlt
  exact ⟨hkcl, hloaded, herror, hpos, hlt⟩

example : satisfiesBranchEquations
    !![0, -1, -1, -1; 1, 0, 0, 1; -1, 1, 1, 0] {0, 1, 2} ∅ ∅ {3}
    ![250, 250, 10, 0] 0 0 ![0, 0, 0, 24] 0 (fun _ => 0)
    (fun _ => ![0, 24, 8 / 9]) (fun _ => ![208 / 9, 8 / 9, 8 / 9, 24])
    (fun _ => ![104 / 1125, 4 / 1125, 4 / 45, -104 / 1125]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    norm_num
  · intro t
    ext e
    fin_cases e <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro t
    ext e
    fin_cases e <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro t e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  · intro t e he
    simp at he
  · intro t e he
    simp at he
  · intro t e he
    have he3 : e = 3 := by simpa using he
    subst e
    norm_num

end PhyslibExtTest.Circuits.VoltmeterLoading
