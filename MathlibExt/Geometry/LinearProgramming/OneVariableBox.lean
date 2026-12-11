/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.LinearProgramming
public import Mathlib.Order.Filter.Extr

/-!
# Linear programs in one bounded nonnegative variable

The linear program `maximise c * x subject to 0 ≤ x ≤ u` in one real variable is feasible
exactly when `u ≥ 0`, and then it is solved by the sign of `c`: the upper bound `u` is optimal
when `c ≥ 0` and `0` is optimal when `c ≤ 0`; when `c = 0` every feasible point is optimal, and
when `u < 0` the program is infeasible. This file defines the choice `boxArgmax c u` over any
linearly ordered field, proves it feasible and optimal when `u ≥ 0`, gives the full set of
optimal points, and identifies the problem with the `LinearProgram 1 1` with constraint matrix
`[1]`, right-hand side `[u]` and objective `[c]`.

## Scope

This is a special case only, of two related questions that are open as recorded on
4 December 2026.

* Problem 9 of S. Smale, *Mathematical problems for the next century*, Math. Intelligencer 20(2),
  1998, pp. 7–15, is posed in the real-number model of computation: is there an algorithm that
  decides the feasibility of a system of linear inequalities `A x ≥ b` with real entries using a
  number of arithmetic operations and comparisons bounded by a polynomial in the dimensions of
  `A`? It asks about feasibility over real inputs, not optimisation over rational ones.
* The strongly polynomial linear programming question is posed for rational data in the
  bit model: is there an algorithm that, for every rational instance `max c ⬝ᵥ x` subject to
  `A x ≤ b`, `x ≥ 0`, decides infeasibility or unboundedness or returns an exact optimum, using a
  number of arithmetic operations and comparisons bounded by a polynomial in the dimensions alone,
  on numbers whose binary size stays polynomial in the binary encoding of the input?

É. Tardos (*A strongly polynomial algorithm to solve combinatorial linear programs*, Operations
Research 34(2), 1986, pp. 250–256) gives an algorithm whose operation count depends on the
encoding of `A` but not on `b` and `c`, and later work settles further special classes, such as
programs with at most two nonzero entries per row or column (STOC 2024).

Nothing here is a general algorithm or a statement about one: the box program has no
unbounded case, and this file proves no running-time or operation-count result.

## Main results

* `boxArgmax_mem_Icc`, `isMaxOn_boxArgmax`: when `u ≥ 0`, `boxArgmax c u` is feasible, and
  no feasible point has a larger value.
* `isMaxOn_Icc_iff`: the optimal points, including the boundary cases `c = 0` and `u = 0`.
* `boxLP`, `feasible_boxLP`, `isMaxOn_boxLP`, `feasible_boxLP_eq_empty`: the same statements for
  the `LinearProgram` in standard inequality form.
-/

@[expose] public section

namespace MathlibExt.Geometry.LinearProgramming.OneVariableBox

open Set MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

section Field

variable {K : Type*} [Field K] [LinearOrder K]

/-- **Sign rule for a one-variable box program.** For the program of maximising $c x$ over
$0 \le x \le u$, the sign rule chooses the upper bound $u$ when $c \ge 0$ and $0$ otherwise. -/
def boxArgmax (c u : K) : K :=
  if 0 ≤ c then u else 0

/-- The sign rule chooses the upper bound when the coefficient is nonnegative. -/
theorem boxArgmax_of_nonneg {c : K} (hc : 0 ≤ c) (u : K) : boxArgmax c u = u := by
  simp [boxArgmax, hc]

/-- The sign rule chooses `0` when the coefficient is negative. -/
theorem boxArgmax_of_neg {c : K} (hc : c < 0) (u : K) : boxArgmax c u = 0 := by
  simp [boxArgmax, not_le.2 hc]

/-- The sign-rule choice is feasible whenever the box is nonempty, that is, when $u \ge 0$. -/
theorem boxArgmax_mem_Icc (c : K) {u : K} (hu : 0 ≤ u) : boxArgmax c u ∈ Icc 0 u := by
  unfold boxArgmax
  split_ifs
  · exact ⟨hu, le_rfl⟩
  · exact ⟨le_rfl, hu⟩

/-- **Optimality of the sign rule.** The sign-rule choice gives $c x$ a value at least that of
every point of $0 \le x \le u$; together with `boxArgmax_mem_Icc` it is an optimal solution
when $u \ge 0$. -/
theorem isMaxOn_boxArgmax [IsStrictOrderedRing K] (c u : K) :
    IsMaxOn (fun x => c * x) (Icc 0 u) (boxArgmax c u) := by
  intro x hx
  simp only [mem_ofPred_eq]
  unfold boxArgmax
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left hx.2 hc
  · simpa using mul_le_mul_of_nonpos_left hx.1 (le_of_lt (not_le.1 hc))

/-- **Optimal value of a one-variable box program.** If $u \ge 0$, the maximum of $c x$ over
$0 \le x \le u$ is $\max(c u, 0)$. -/
theorem mul_boxArgmax [IsStrictOrderedRing K] (c : K) {u : K} (hu : 0 ≤ u) :
    c * boxArgmax c u = max (c * u) 0 := by
  unfold boxArgmax
  split_ifs with hc
  · exact (max_eq_left (mul_nonneg hc hu)).symm
  · have hcu : c * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hc)) hu
    simpa using (max_eq_right hcu).symm

/-- **Optimal points of a one-variable box program.** A feasible point $x$ of the program of
maximising $c x$ over $0 \le x \le u$ is optimal exactly when $x = u$ if $c > 0$ and $x = 0$ if
$c < 0$; in particular every feasible point is optimal when $c = 0$. -/
theorem isMaxOn_Icc_iff [IsStrictOrderedRing K] {c u x : K} (hx : x ∈ Icc 0 u) :
    IsMaxOn (fun y => c * y) (Icc 0 u) x ↔ (0 < c → x = u) ∧ (c < 0 → x = 0) := by
  have hu : 0 ≤ u := hx.1.trans hx.2
  constructor
  · intro h
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have := h (show u ∈ Icc 0 u from ⟨hu, le_rfl⟩)
      exact le_antisymm hx.2 (le_of_mul_le_mul_left this hc)
    · have := h (show (0 : K) ∈ Icc 0 u from ⟨le_rfl, hu⟩)
      simp only [mem_ofPred_eq, mul_zero] at this
      exact le_antisymm (nonpos_of_mul_nonneg_right this hc) hx.1
  · rintro ⟨hpos, hneg⟩ y hy
    simp only [mem_ofPred_eq]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · rw [hneg hc]
      simpa using mul_le_mul_of_nonpos_left hy.1 (le_of_lt hc)
    · simp
    · rw [hpos hc]
      exact mul_le_mul_of_nonneg_left hy.2 (le_of_lt hc)

end Field

/-- **One-variable box program in standard inequality form.** The linear program in one
variable with objective $c$, constraint matrix $[1]$ and right-hand side $[u]$: maximise $c x$
subject to $x \le u$ and $x \ge 0$. -/
def boxLP (c u : ℝ) : LinearProgram 1 1 where
  c := ![c]
  b := ![u]
  A := !![1]

/-- The feasible region of `boxLP c u` consists of the vectors whose coordinate lies in
$[0, u]$. -/
theorem feasible_boxLP (c u : ℝ) : (boxLP c u).feasible = {x | x 0 ∈ Icc 0 u} := by
  ext x
  simp only [LinearProgram.mem_feasible_iff, boxLP, mem_ofPred_eq, mem_Icc, Pi.le_def,
    Fin.forall_fin_one, Pi.zero_apply]
  simp [Matrix.mulVec, dotProduct, and_comm]

/-- The objective of `boxLP c u` at `x` is $c x_0$. -/
theorem objective_boxLP (c u : ℝ) (x : Fin 1 → ℝ) : (boxLP c u).objective x = c * x 0 := by
  simp [LinearProgram.objective, boxLP, dotProduct]

/-- **Sign rule solves the box program.** If $u \ge 0$, the vector whose coordinate is the
sign-rule choice `boxArgmax c u` is a feasible optimal solution of `boxLP c u`. -/
theorem isMaxOn_boxLP (c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ![boxArgmax c u] ∈ (boxLP c u).feasible ∧
      IsMaxOn (boxLP c u).objective (boxLP c u).feasible ![boxArgmax c u] := by
  rw [feasible_boxLP]
  refine ⟨boxArgmax_mem_Icc c hu, fun x hx => ?_⟩
  simp only [mem_ofPred_eq, objective_boxLP, Matrix.cons_val_zero]
  exact isMaxOn_boxArgmax c u hx

/-- **Infeasible box program.** If $u < 0$, the feasible region of `boxLP c u` is empty. -/
theorem feasible_boxLP_eq_empty (c : ℝ) {u : ℝ} (hu : u < 0) : (boxLP c u).feasible = ∅ := by
  rw [feasible_boxLP, Icc_eq_empty_of_lt hu]
  simp

end MathlibExt.Geometry.LinearProgramming.OneVariableBox
