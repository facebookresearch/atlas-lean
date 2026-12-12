/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr

/-!
# Representer theorem for relaxed metric learning

Vert, Qiu and Noble learn a squared Mahalanobis distance from finitely many labelled pairs of
feature vectors. Their optimization variables are a threshold `γ`, a symmetric matrix `M` and one
nonnegative slack variable per training pair. The loss is the squared Frobenius norm of `M` plus a
positive multiple of the sum of the slacks. Interacting pairs must have distance at most `γ - 1`
up to slack; non-interacting pairs must have distance at least `γ + 1` up to slack.

The source additionally requires `M` to be positive semidefinite and claims the representer theorem
with that constraint. The projection step in its proof does not preserve positive semidefiniteness:
Frobenius orthogonality to every rank-one training matrix does not imply that the orthogonal
component vanishes on the span of the training differences. This module states the result for the
relaxation the source itself identifies immediately before that step: `M` is still symmetric, but
has no positive-semidefiniteness constraint.

A `RelaxedCandidate` contains all three optimization variables, and `IsRelaxedSolution` says that
it is feasible and globally minimizes the source objective over the relaxed feasible set. It does
not assert that a minimizer exists. Given any such minimizer, `representerCoefficients` requests
coefficients expressing its matrix as a linear combination of the rank-one matrices of the
training differences.

## Reference

* J.-P. Vert, J. Qiu and W. S. Noble, *A new pairwise kernel for biological network inference with
  support vector machines*, BMC Bioinformatics 8 (Suppl 10) (2007), S8,
  <https://doi.org/10.1186/1471-2105-8-S10-S8>, section “Distance metric learning”, equations
  (8)–(10), Theorem 1 and its proof.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Omics.MetricLearningRepresenterWanted

open Matrix
open scoped BigOperators

/-- The variables of the relaxed metric-learning problem: the separating threshold `gamma`, a
square real matrix `metric`, and one slack value for every indexed training pair. -/
structure RelaxedCandidate (p : ℕ) (T : Type*) where
  gamma : ℝ
  metric : Matrix (Fin p) (Fin p) ℝ
  slack : T → ℝ

/-- The squared Mahalanobis value `(x - x')ᵀ M (x - x')`. No positivity of `M` is assumed. -/
def pairDistance {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (x x' : Fin p → ℝ) : ℝ :=
  (x - x') ⬝ᵥ (M *ᵥ (x - x'))

/-- The squared Frobenius norm `∑ i, ∑ j, M i j ^ 2` of a finite real matrix. -/
def frobeniusSq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

/-- Feasibility for the relaxed form of equations (8)–(9). `interacting` indexes the interacting
training pairs; every other indexed pair is non-interacting. The matrix remains symmetric, and
only the positive-semidefiniteness constraint is dropped. Every slack variable is constrained and
appears in the objective. -/
def IsRelaxedFeasible {p : ℕ} {T : Type*} [DecidableEq T]
    (left right : T → Fin p → ℝ) (interacting : Finset T)
    (q : RelaxedCandidate p T) : Prop :=
  q.metric.IsSymm ∧
    (∀ t, 0 ≤ q.slack t) ∧
      ∀ t, if t ∈ interacting then
        pairDistance q.metric (left t) (right t) ≤ q.gamma - 1 + q.slack t
      else
        q.gamma + 1 - q.slack t ≤ pairDistance q.metric (left t) (right t)

/-- The relaxed metric-learning objective `‖M‖_F² + C ∑ t, ζ_t`. -/
def objective {p : ℕ} {T : Type*} [Fintype T]
    (C : ℝ) (q : RelaxedCandidate p T) : ℝ :=
  frobeniusSq q.metric + C * ∑ t, q.slack t

/-- A feasible global minimizer of the metric-learning problem after dropping only the constraint
that `M` be positive semidefinite. This predicate assumes a particular minimizer; it makes no
existence claim. -/
def IsRelaxedSolution {p : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (left right : T → Fin p → ℝ) (interacting : Finset T) (C : ℝ)
    (q : RelaxedCandidate p T) : Prop :=
  IsRelaxedFeasible left right interacting q ∧
    IsMinOn (objective C) {r | IsRelaxedFeasible left right interacting r} q

/-- **Representer theorem for relaxed metric learning.** Let `T` be a finite indexed collection of
training pairs of `p`-dimensional real feature vectors, split by `interacting` into interacting and
non-interacting pairs, and let `C > 0`. If `(γ, M, ζ)` is a feasible global minimizer of equations
(8)–(9) after dropping only `M ≽ 0` (so `M` is still symmetric), then there are real coefficients
`α_t` such that

`M = ∑ t, α_t (left_t - right_t) (left_t - right_t)ᵀ`.

The conclusion is conditional on the supplied minimizer and does not assert existence. The output
is the coefficient family together with the representation, so it is a missing construction and
uses `def_wanted`.

Source: J.-P. Vert, J. Qiu and W. S. Noble, “A new pairwise kernel for biological network inference
with support vector machines”, BMC Bioinformatics 8 (Suppl 10) (2007), S8, section “Distance
metric learning”, equations (8)–(10), Theorem 1 and the sentence identifying the theorem without
`M ≽ 0` as the ordinary representer theorem. -/
public def_wanted representerCoefficients {p : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (left right : T → Fin p → ℝ) (interacting : Finset T) (C : ℝ) (_hC : 0 < C)
    (q : RelaxedCandidate p T) (_hq : IsRelaxedSolution left right interacting C q) :
    {α : T → ℝ //
      q.metric = ∑ t, α t • vecMulVec (left t - right t) (left t - right t)}

end WantedExt.Biology.Omics.MetricLearningRepresenterWanted
