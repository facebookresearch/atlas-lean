/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Correlated fair priorities and the chance of keeping a first-choice seat -/

@[expose] public section
namespace MathlibExt.GameTheory.CoupledSchoolTieBreaks
open Finset

/-- **Student two's first-choice indicator after deferred acceptance.** Schools have
one seat each. Students zero and one rank them $X,Y,Z$, while student two ranks them
$Y,Z,X$. Thus $X$ keeps its preferred applicant and the rejected applicant next applies
to $Y$. Two keeps $Y$ if it has priority over this applicant; whoever loses gets $Z$.
At each of $X,Y$ the priority code gives one of $012,021,102,120,201,210$ in that order.
The output is one if two keeps $Y$ and zero otherwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, concerns assignments
with capacities. The preferences and lottery over strict priority orders are defined here. -/
def keep (i j : Fin 6) : ℝ :=
  let r : Fin 6 → Fin 3 → ℕ := ![![0, 1, 2],![0, 2, 1],![1, 0, 2],![2, 0, 1],![1, 2, 0],![2, 1, 0]]
  let rejected := if r i 0<r i 1 then 1 else 0
  if r j 2<r j rejected then 1 else 0

/-- **Uniform school priorities permit any retention chance from one third to two thirds.**
Each school separately draws a uniform strict order over the three students, but the
two lotteries may be coupled. The probability that two keeps its first choice ranges
over the entire closed interval $[1/3,2/3]$. Common priority attains the upper endpoint;
reversing the order at the second school attains the lower one. For the other two
students exactly one always gets its first choice, and the expected number getting
one of their top two choices is two minus the retention probability. Thus the change
from reverse to common priorities benefits two but lowers the others' combined chances.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, asks about assignments.
The sharp range for correlated priority draws and its opposing effects are proved here. -/
theorem couplings :
    let fair := fun P : Fin 6 → Fin 6 → ℝ => (∀ i j, 0≤P i j) ∧
      (∀ i, (∑ j, P i j)=1 / 6) ∧ ∀ j, (∑ i, P i j)=1 / 6
    let C := fun (i j : Fin 6) => if i=j then (1 / 6 : ℝ) else 0
    let rev : Fin 6 → Fin 6 := ![5, 3, 4, 1, 2, 0]
    let R := fun (i j : Fin 6) => if j=rev i then (1 / 6 : ℝ) else 0
    let E := fun P : Fin 6 → Fin 6 → ℝ => ∑ j,∑ i, P i j * keep i j
    fair C ∧ fair R ∧ E C=2 / 3 ∧ E R=1 / 3 ∧
      (∀ t : ℝ, (∃ P, fair P ∧ E P=t) ↔ t ∈ Set.Icc (1 / 3) (2 / 3)) ∧
      ∀ P, fair P → (∑ j,∑ i, P i j * (2 - keep i j))=2 - E P := by
  intro fair C rev R E
  have cFair : fair C := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j; dsimp [C]; split <;> norm_num
    all_goals intro k; fin_cases k <;> norm_num [C, Fin.sum_univ_succ]
  have rFair : fair R := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j; dsimp [R]; split <;> norm_num
    all_goals intro k; fin_cases k <;> norm_num [R, rev, Fin.sum_univ_succ]
  have ec : E C=2 / 3 := by norm_num [E, C, keep, Fin.sum_univ_succ]
  have er : E R=1 / 3 := by norm_num [E, R, rev, keep, Fin.sum_univ_succ]
  let L : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 1]
  let U : Fin 6 → ℝ := ![0, 1, 0, 1, 1, 1]
  have cell (i j : Fin 6) : L j ≤ keep i j ∧ keep i j ≤ U j := by
    fin_cases i <;> fin_cases j <;> norm_num [L, U, keep]
  refine ⟨cFair, rFair, ec, er, ?_, ?_⟩
  · intro t; constructor
    · rintro ⟨P, h, rfl⟩
      have sumW (w : Fin 6 → ℝ) : (∑ j,∑ i, P i j * w j)=∑ j, (1 / 6 : ℝ) * w j := by
        simp_rw [← sum_mul, h.2.2]
      have low : (∑ j,∑ i, P i j * L j) ≤ E P := sum_le_sum fun j _ => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (cell i j).1 (h.1 i j)
      have high : E P ≤ (∑ j,∑ i, P i j * U j) := sum_le_sum fun j _ => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (cell i j).2 (h.1 i j)
      rw [sumW] at low high; norm_num [L, U, Fin.sum_univ_succ] at low high; exact ⟨low, high⟩
    · intro ht; let a := 3 * t - 1; have h0 : 0≤a := by dsimp [a]; linarith only [ht.1]
      have h1 : 0≤1 - a := by dsimp [a]; linarith only [ht.2]
      let P := fun i j => a * C i j + (1 - a) * R i j
      refine ⟨P,⟨fun i j => add_nonneg (mul_nonneg h0 (cFair.1 i j))
        (mul_nonneg h1 (rFair.1 i j)), ?_, ?_⟩, ?_⟩
      · intro i; dsimp [P]; rw [sum_add_distrib,← mul_sum,← mul_sum, cFair.2.1, rFair.2.1]; ring
      · intro j; dsimp [P]; rw [sum_add_distrib,← mul_sum,← mul_sum, cFair.2.2, rFair.2.2]; ring
      · dsimp [P, E]; simp_rw [add_mul, mul_assoc, sum_add_distrib,← mul_sum]
        change a * E C + (1 - a) * E R=t; rw [ec, er]; dsimp [a]; ring
  · intro P h; dsimp [E]; simp_rw [mul_sub, sum_sub_distrib,← sum_mul, h.2.2]
    norm_num

end MathlibExt.GameTheory.CoupledSchoolTieBreaks
