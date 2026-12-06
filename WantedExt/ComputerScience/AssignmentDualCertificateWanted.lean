/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-- For a real square cost matrix, dual-feasible row and column potentials that are tight
along a permutation certify that permutation as a minimum-cost assignment.

Source: T. Ralphs, *Introduction to Mathematical Programming*, IE406 Lecture 19,
Lehigh University, slides "The Dual of the Assignment Problem" and
"The Complementary Slackness Conditions",
https://coral.ise.lehigh.edu/~ted/files/ie406/lectures/Lecture19.pdf.
The ATLAS page "Dual certificate for the assignment problem" derives this minimization
form; negating the source's maximization costs and potentials gives the convention here. -/
public theorem_wanted assignment_cost_le_of_dual_certificate (n : ℕ)
    (w : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hfeas : ∀ i j, u i + v j ≤ w i j)
    (htight : ∀ i, u i + v (σ i) = w i (σ i)) :
    ∀ τ : Equiv.Perm (Fin n), ∑ i, w i (σ i) ≤ ∑ i, w i (τ i)
