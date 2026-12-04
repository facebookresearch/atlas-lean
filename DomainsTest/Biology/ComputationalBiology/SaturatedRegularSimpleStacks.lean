/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! Tests for saturated regular simple stacks.

* `arcs`, `IsNoncrossing`, `degree`: the arcs on $[3]$, a nesting and a crossing pair of arcs,
  degrees in a diagram with two arcs at vertex $1$.
* `IsRegularSimpleStack`: a nested 2-regular simple stack on $[5]$, and diagrams that fail by arc
  length, by degree, by a crossing and by an arc outside $[n]$.
* `IsExtendedRegularSimpleStack`: two arcs at the terminal vertex $1$ are allowed, two arcs at an
  inner vertex are not.
* `IsSaturated`: $\{(1, 3)\}$ is saturated on $[3]$ and on $[5]$ but not on $[6]$, where $(4, 6)$
  can be added; the empty diagram is not saturated on $[3]$.
* The counts, evaluated from the definitions: $R_s(4, 1; 2) = 3$, $R_s(5, 1; 2) = 4$,
  $R_s(5, 2; 2) = 1$, $R_s(3, 1; 1) = 3$ and $R_s(4, 0; 2) = 0$; the largest numbers of arcs
  $\lfloor (n + 1 - m)/2 \rfloor$; $LO_0(4) = 3$ and $LO_2(4) = 0$; $ELO(4, 2) = 2$ while
  $R_s(4, 2; 2) = 0$, and $ELO(4, 1) = 0$.
* The coefficient formula: constant coefficients of `stackNumerator` and `stackSeries`, the value
  $1 = R_s(0, 0; 1)$ at $m = 1$, the value $0 \ne 1 = R_s(0, 0; 2)$ at $m = 2$ (the formula is
  stated for $n \ge m - 1$), and $0$ for $2k > n$.
* `intChoose`, `saturatedFormulaTwo`: binomials with negative and too large lower index; the
  values $4$, $1$, $3$ and $6$ of the binomial formula agree with $R_s(5, 1; 2)$,
  $R_s(5, 2; 2)$, $R_s(4, 1; 2)$ and $R_s(6, 2; 2)$, while at $n = 0$ it gives $0 \ne 1$.
* `extendedP1`, ..., `extendedP4`, `extendedFormula`: values of the weights, the factor $t - 1$
  of $P_4$, the zero denominators at $k \le 2$, and $ELO(6, 3) = 3$, $ELO(7, 3) = 18$,
  $ELO(8, 4) = 5$, $ELO(9, 3) = 73$ and $ELO(6, 4) = 0$ from the formula (these values agree with
  a direct enumeration of the stacks).
* The proved results at concrete arguments. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks MvPowerSeries

/-! ### Arcs, crossings and degrees -/

example : arcs 3 = {(1, 2), (1, 3), (2, 3)} := by decide

example : (1, 1) ∉ arcs 3 ∧ (2, 1) ∉ arcs 3 ∧ (1, 4) ∉ arcs 3 ∧ (0, 2) ∉ arcs 3 := by decide

example : IsNoncrossing {(1, 4), (2, 3)} := by decide

example : ¬ IsNoncrossing {(1, 3), (2, 4)} := by decide

example : degree {(1, 4), (1, 6)} 1 = 2 ∧ degree {(1, 4), (1, 6)} 4 = 1 ∧
    degree {(1, 4), (1, 6)} 2 = 0 := by decide

/-! ### Stacks -/

example : IsRegularSimpleStack 2 5 {(1, 5), (2, 4)} := by decide

/-- An arc of length $1$ is not 2-regular. -/
example : ¬ IsRegularSimpleStack 2 5 {(1, 2)} := by decide

/-- Two arcs at vertex $1$ break simplicity. -/
example : ¬ IsRegularSimpleStack 2 5 {(1, 3), (1, 5)} := by decide

/-- A crossing pair of arcs is not a stack. -/
example : ¬ IsRegularSimpleStack 2 4 {(1, 3), (2, 4)} := by decide

/-- An arc ending outside $[n]$ is not an arc on $[n]$. -/
example : ¬ IsRegularSimpleStack 2 4 {(1, 5)} := by decide

example : IsRegularSimpleStack 1 2 {(1, 2)} ∧ ¬ IsRegularSimpleStack 2 2 {(1, 2)} := by decide

example : IsExtendedRegularSimpleStack 2 6 {(1, 3), (1, 6)} ∧
    ¬ IsRegularSimpleStack 2 6 {(1, 3), (1, 6)} := by decide

/-- Inner vertices keep degree at most $1$ in an extended stack. -/
example : ¬ IsExtendedRegularSimpleStack 2 6 {(2, 4), (2, 6)} := by decide

example : IsExtendedRegularSimpleStack 2 6 {(1, 6), (1, 3), (4, 6)} := by decide

example : ¬ IsExtendedRegularSimpleStack 2 6 {(1, 6), (1, 4), (2, 6)} := by decide

/-! ### Saturation -/

example : IsSaturated (IsRegularSimpleStack 2 3) 3 {(1, 3)} := by decide

example : IsSaturated (IsRegularSimpleStack 2 5) 5 {(1, 3)} := by decide

/-- On $[6]$ the arc $(4, 6)$ can be added to $\{(1, 3)\}$. -/
example : ¬ IsSaturated (IsRegularSimpleStack 2 6) 6 {(1, 3)} := by decide

example : ¬ IsSaturated (IsRegularSimpleStack 2 3) 3 ∅ := by decide

example : IsSaturated (IsExtendedRegularSimpleStack 2 4) 4 {(1, 3), (1, 4)} ∧
    ¬ IsSaturated (IsRegularSimpleStack 2 4) 4 {(1, 3), (1, 4)} := by decide

/-! ### Counts -/

example : saturatedCount 2 4 1 = 3 := by decide

example : saturatedCount 2 4 0 = 0 ∧ saturatedCount 2 4 2 = 0 := by decide

example : saturatedCount 2 5 1 = 4 ∧ saturatedCount 2 5 2 = 1 := by decide +kernel

example : saturatedCount 1 3 1 = 3 := by decide

example : maxArcs 2 4 = 1 := by decide

example : maxArcs 2 5 = 2 ∧ maxArcs 2 0 = 0 ∧ maxArcs 3 9 = 3 ∧ maxArcs 4 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [maxArcs_eq (by norm_num)]

example : kSaturatedCount 0 4 = 3 := by decide

example : kSaturatedCount 2 4 = 0 := by decide

example : extendedSaturatedCount 4 2 = 2 ∧ extendedSaturatedCount 4 1 = 0 := by decide

/-! ### The coefficient formula -/

example : constantCoeff (stackNumerator 1) = 1 := by
  simp [stackNumerator]

example : constantCoeff (stackNumerator 2) = 0 := by
  simp [stackNumerator]

example : constantCoeff (stackSeries 1 0) = 1 := by
  simp [stackSeries, stackNumerator, constantCoeff_inv]

example : constantCoeff (stackSeries 2 0) = 0 := by
  simp [stackSeries, stackNumerator, constantCoeff_inv]

/-- At $m = 1$ and $n = k = 0$ the formula gives $1 = R_s(0, 0; 1)$. -/
example : saturatedFormula 1 0 0 = 1 ∧ saturatedCount 1 0 0 = 1 := by
  refine ⟨?_, by decide⟩
  simp [saturatedFormula, coeff_zero_eq_constantCoeff_apply, stackSeries, stackNumerator,
    constantCoeff_inv]

/-- At $m = 2$ and $n = 0 < m - 1$ the formula gives $0$, while $R_s(0, 0; 2) = 1$. -/
example : saturatedFormula 2 0 0 = 0 ∧ saturatedCount 2 0 0 = 1 :=
  ⟨saturatedFormula_eq_zero (by norm_num) 0, by decide⟩

example : saturatedFormula 1 1 1 = 0 := by
  simp [saturatedFormula]

/-! ### The binomial formula for `m = 2` -/

example : intChoose 4 2 = 6 ∧ intChoose 4 (-1) = 0 ∧ intChoose 2 3 = 0 := by decide

example : saturatedFormulaTwo 5 1 = 4 ∧ saturatedFormulaTwo 5 2 = 1 ∧
    saturatedFormulaTwo 4 1 = 3 ∧ saturatedFormulaTwo 6 2 = 6 := by decide +kernel

example : saturatedFormulaTwo 5 1 = saturatedCount 2 5 1 := by decide +kernel

/-- At $n = 0$ the binomial formula gives $0$, while $R_s(0, 0; 2) = 1$. -/
example : saturatedFormulaTwo 0 0 = 0 ∧ saturatedCount 2 0 0 = 1 := by decide +kernel

/-! ### The extended formula -/

example : extendedP1 3 1 = 1 / 2 ∧ extendedP2 3 1 = 7 / 4 ∧ extendedP3 3 1 = 1 / 2 := by
  decide +kernel

example : extendedP1 3 2 = 5 / 21 ∧ extendedP2 3 2 = 1 / 2 ∧ extendedP3 3 2 = 1 / 7 ∧
    extendedP4 3 2 = 1 / 42 := by decide +kernel

example : extendedP2 4 2 = 53 / 80 ∧ extendedP4 4 2 = 3 / 80 := by decide +kernel

/-- The factor $t - 1$ makes $P_4(k, 1) = 0$. -/
example : extendedP4 3 1 = 0 ∧ extendedP4 5 1 = 0 := by decide +kernel

/-- For $k = 2$ the falling factorial $(k + 1)_4$ is $0$. -/
example : extendedP2 2 1 = 0 ∧ extendedP4 2 2 = 0 := by decide +kernel

example : extendedFormula 6 3 = 3 ∧ extendedFormula 7 3 = 18 := by decide +kernel

example : extendedFormula 8 4 = 5 ∧ extendedFormula 9 3 = 73 ∧ extendedFormula 6 4 = 0 := by
  decide +kernel

/-! ### The proved results at concrete arguments -/

example : saturatedCount 5 4 0 = 1 ∧ saturatedCount 5 4 2 = 0 :=
  ⟨saturatedCount_zero_of_le (by norm_num), saturatedCount_succ_of_le (by norm_num) 1⟩

example : saturatedFormula 7 3 2 = 0 := saturatedFormula_eq_zero (by norm_num) 2

example : kSaturatedCount 1 6 = saturatedCount 2 6 1 := kSaturatedCount_eq 1 6 (by norm_num)

example : kSaturatedCount 3 6 = 0 := kSaturatedCount_eq_zero (by norm_num)

example (D : Finset (ℕ × ℕ)) (hD : IsRegularSimpleStack 3 3 D) : D = ∅ :=
  eq_empty_of_le le_rfl hD

example : 2 * ({(1, 5), (2, 4)} : Finset (ℕ × ℕ)).card + (2 - 1) ≤ 5 :=
  card_le_of_isRegularSimpleStack (by decide) ⟨(1, 5), by decide⟩

example : kSaturatedCount 0 0 = 1 := kSaturatedCount_small.1

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
