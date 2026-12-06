/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix

namespace Matrix

/-- **Galerkin coarsening for the one-dimensional Dirichlet model.** For even `N ≥ 4`,
the second-difference matrix at spacing `h = 1 / N`, linear interpolation `Q`, and
full weighting `P = (1 / 2) • Qᵀ` give exactly the second-difference matrix at
spacing `H = 2 * h`. Fine index `i` represents node `(i.val + 1) * h`, and coarse
index `j` represents node `(j.val + 1) * H`. Omitting boundary columns implements
zero endpoint values, including in the interpolation of the first and last midpoints.

With presmoother `B` and postsmoother `Bᵀ`, the exact two-grid error matrix `E`
is symmetric in the energy inner product: `Eᵀ * A_h = A_h * E`. The same
coarsening identity applies at every hierarchy level whose interval count is even
and at least four, by instantiating `N` with that level's interval count.

See D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
Equations*, 2017–2018 version (22 March 2018), Chapter 3, §3, equation (3.9) and
Algorithms 3.1–3.2:
<https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>.
The product order follows Algorithm 3.1. See also B. Seibold, *18.336 Numerical
Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009,
lecture 11:
<https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec11/>. -/
theorem_wanted galerkinCoarseGrid1D
    (N : ℕ) (hN : 4 ≤ N) (hEven : Even N)
    (h H : ℝ) (hh : h = 1 / (N : ℝ)) (hH : H = 2 * h)
    (A_h : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (A_H : Matrix (Fin (N / 2 - 1)) (Fin (N / 2 - 1)) ℝ)
    (Q : Matrix (Fin (N - 1)) (Fin (N / 2 - 1)) ℝ)
    (P : Matrix (Fin (N / 2 - 1)) (Fin (N - 1)) ℝ)
    (hA_h : ∀ i j, A_h i j = (h ^ 2)⁻¹ *
      (if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0))
    (hA_H : ∀ i j, A_H i j = (H ^ 2)⁻¹ *
      (if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0))
    (hQ : ∀ i j, Q i j =
      if i.val = 2 * j.val + 1 then 1
      else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 / 2 else 0)
    (hP : P = (1 / 2 : ℝ) • Qᵀ) :
    P * A_h * Q = A_H ∧
      ∀ B : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ,
        let E := (1 - Bᵀ * A_h) * (1 - Q * A_H⁻¹ * P * A_h) * (1 - B * A_h)
        Eᵀ * A_h = A_h * E

end Matrix
