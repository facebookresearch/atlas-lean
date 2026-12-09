/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.List.FinRange

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning

/-- The data $x$, $k$, $u$ and $\hat g$ form a shifted-softmax evaluation when $\hat g$ is the
output of the two-pass shifted softmax with shift index $k$ under relative errors at most $u$: there
exist an order of the indices other than $k$ and errors $\delta\mathrm{sub}_i, \delta\mathrm{exp}_i,
\delta\mathrm{add}_i, \delta\mathrm{div}_i, \delta\mathrm{den}$ of absolute value at most $u$
such that, with $z_i = (x_i - x_k)(1 + \delta\mathrm{sub}_i)$ and
$w_i = \exp(z_i)(1 + \delta\mathrm{exp}_i)$, starting from $s = 0$ and updating
$s = (s + w_i)(1 + \delta\mathrm{add}_i)$ along that order, $d = (1 + s)(1 + \delta\mathrm{den})$
is computed once and $\hat g_i = (w_i / d)(1 + \delta\mathrm{div}_i)$ for every $i$.
The exponential at $k$ is rounded too, while the denominator uses the literal $1$. The
predicate allows any $k$ and any order; the rounding-error bound requires $k$ to be an index of
a maximal entry.

Source: P. Blanchard, D. J. Higham and N. J. Higham, MIMS EPrint 2019.16, Algorithm 4.1,
whose line 1 selects $a = x_k = \max_i x_i$ and whose lines 3–5 loop over `i = 1:n` and add the
weight only for $i \ne k$; the predicate generalizes this to any $k$ and any order. -/
def IsShiftedSoftmaxEvaluation {n : ℕ} (x : Fin n → ℝ) (k : Fin n)
    (u : ℝ) (gHat : Fin n → ℝ) : Prop :=
  ∃ (order : List (Fin n)) (z w : Fin n → ℝ)
    (δsub δexp δadd δdiv : Fin n → ℝ) (δden d : ℝ),
    order.Perm ((List.finRange n).filter (fun i => i != k)) ∧
    (∀ i, |δsub i| ≤ u) ∧
    (∀ i, |δexp i| ≤ u) ∧
    (∀ i, |δadd i| ≤ u) ∧
    (∀ i, |δdiv i| ≤ u) ∧
    |δden| ≤ u ∧
    (∀ i, z i = (x i - x k) * (1 + δsub i)) ∧
    (∀ i, w i = Real.exp (z i) * (1 + δexp i)) ∧
    d = (1 + order.foldl (fun s i => (s + w i) * (1 + δadd i)) 0) *
      (1 + δden) ∧
    ∀ i, gHat i = (w i / d) * (1 + δdiv i)

/-- For fixed nonempty finite real scores, the two-pass shifted softmax has
relative infinity-norm error at most
`(n + 2 + 2 * (x_max - x_min)) * u + C * u^2` for sufficiently small positive
unit roundoff. The constants are uniform over the maximizing and minimizing
indices, accumulation orders, and all admissible per-operation rounding errors.
The norm on `Fin n → ℝ` is the infinity norm. For `u < 1`, an exponential that underflows
to zero violates the model; a subnormal result may still satisfy it. This task differs from
`Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax.exists_relative_error_le`, whose evaluation
fixes the index order and rounds `1 + s` separately for each coordinate.

Source: P. Blanchard, D. J. Higham and N. J. Higham, "Accurately computing the
log-sum-exp and softmax functions", IMA Journal of Numerical Analysis 41(4)
(2021), MIMS EPrint 2019.16, Algorithm 4.1 and Theorem 4.3, with the basic arithmetic model
(1.7) of Section 1 and the exponential error of (2.3) and (3.1). -/
theorem_wanted softmax_shifted_rounding_error (n : ℕ) (hn : 1 ≤ n)
    (x : Fin n → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ (k l : Fin n) (hmax : ∀ i, x i ≤ x k) (hmin : ∀ i, x l ≤ x i)
        (u : ℝ) (hu : 0 < u) (hu₀ : u ≤ u₀)
        (gHat : Fin n → ℝ) (heval : IsShiftedSoftmaxEvaluation x k u gHat),
        ‖softmax x - gHat‖ / ‖softmax x‖ ≤
          ((n : ℝ) + 2 + 2 * (x k - x l)) * u + C * u ^ 2

end Cslib.MachineLearning
