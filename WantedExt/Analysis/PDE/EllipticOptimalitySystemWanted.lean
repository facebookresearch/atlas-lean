/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.EllipticOptimalControl
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Analysis.PDE.EllipticOptimalitySystemWanted

open Filter MeasureTheory Set
open MathlibExt.Analysis.PDE.EllipticOptimalControl
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Optimality system for linear-quadratic elliptic optimal control.** On a bounded open
subset `U` of positive-dimensional Euclidean space, let `β ∈ L^∞(U)` be a coefficient,
`y_Ω ∈ L²(U)` a desired state, `u_a ≤ u_b` in `L²(U)` box bounds, and `λ > 0`. The state
`S u` weakly solves `-Δy = βu` and the adjoint `P u` weakly solves `-Δp = y_Ω - Su`,
both with homogeneous Dirichlet data. Then the box-constrained tracking problem has a
unique minimizer; an admissible control is optimal if and only if it equals the pointwise
clamp of `βp/λ` into `[u_a, u_b]` almost everywhere; and the unconstrained problem has a
unique minimizer, equal to `βp/λ` almost everywhere, whose state weakly solves
`-Δy = β²p/λ`.

The page asks for a bounded Lipschitz domain; the weak theory needs only a bounded open
set, and the box is nonempty since it contains its lower bound.

Source: S. Volkwein, *Optimal Control of Elliptic Partial Differential Equations*,
University of Konstanz lecture notes,
https://www.math.uni-konstanz.de/numerik/personen/volkwein/teaching/Optimal-Control-EPDEs.pdf,
Theorems 2.10, 2.12, 2.14, 2.15 (existence and uniqueness), Lemmas 3.13-3.14,
Definition 3.16, Theorem 3.17 (adjoint and variational inequality), Theorems 3.19-3.20
(projection formula and unconstrained system), Theorem 3.21 (multiplier form). -/
theorem_wanted elliptic_optimality_system {n : ℕ} {U : Set (E n)}
    (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : Lp ℝ ⊤ (volume.restrict U))
    (desired a b : Lp ℝ 2 (volume.restrict U)) (hab : a ≤ b)
    {lam : ℝ} (hlam : 0 < lam) :
    let S := controlToState hn hU hb β
    let P := adjointState hn hU hb β desired
    let J := trackingCost hn hU hb β desired lam
    (∀ u : Lp ℝ 2 (volume.restrict U), MemH10On U (S u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => β x * u x) (S u) ∧
      MemH10On U (P u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => desired x - S u x) (P u)) ∧
    (∃! u : Lp ℝ 2 (volume.restrict U), u ∈ Icc a b ∧ IsMinOn J (Icc a b) u) ∧
    (∀ u ∈ Icc a b, IsMinOn J (Icc a b) u ↔
      (u : E n → ℝ) =ᵐ[volume.restrict U]
        fun x => min (b x) (max (a x) (β x * P u x / lam))) ∧
    (∃! u : Lp ℝ 2 (volume.restrict U), IsMinOn J univ u) ∧
    (∀ u : Lp ℝ 2 (volume.restrict U), IsMinOn J univ u →
      (u : E n → ℝ) =ᵐ[volume.restrict U] (fun x => β x * P u x / lam) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => (β x) ^ 2 * P u x / lam) (S u))

end MathlibExt.Analysis.PDE.EllipticOptimalitySystemWanted
