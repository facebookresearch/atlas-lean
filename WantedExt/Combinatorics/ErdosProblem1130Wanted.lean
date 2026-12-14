/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1130
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.Polynomial.Lagrange
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem1130Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-1130`), CC BY 4.0. -/

/-- Extended nodes with `x₀ = -1` and `x_{n+1} = 1`: `z 0 = -1`,
`z (i+1) = x i` for `i < n`, `z (n+1) = 1`. -/
def extendedNode {n : ℕ} (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (Fin.cons (-1 : ℝ) x) (1 : ℝ)

/-- Erdős Problem: Is `Υ(x₁,…,xₙ) ≪ log n` uniformly?
For `x₁,…,xₙ ∈ [-1,1]` distinct let `l_k` be as above and
`Υ = min_{0 ≤ i ≤ n} max_{x ∈ [x_i,x_{i+1}]} ∑_k |l_k(x)|`
with `x₀ = -1`, `x_{n+1}=1` and intervals formed after sorting.
`≪` is rendered as `∃ absolute C>0 ∀ n≥2 ∀ distinct nodes in [-1,1], Υ ≤ C·log n`.
Formally `Υ ≤ B` is encoded as existence of a strictly monotone
rearrangement `y` with the same range as `x` and an index `i : Fin (n+1)`
such that `∑_k|l_k(t)| ≤ B` for every `t` in the closed interval
`[z_i, z_{i+1}]` where `z = extendedNode y`. This is equivalent to
`min_i max_{[z_i,z_{i+1}]} ≤ B`; the Lebesgue function is
permutation-invariant so it may be evaluated at the original `x`. -/
noncomputable def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (x : Fin n → ℝ),
        (∀ i, -1 ≤ x i ∧ x i ≤ 1) →
        Function.Injective x →
        ∃ (y : Fin n → ℝ), StrictMono y ∧ Set.range y = Set.range x ∧
          ∃ i : Fin (n + 1),
            ∀ t : ℝ, t ∈ Set.Icc (extendedNode y (Fin.castSucc i)) (extendedNode y (Fin.succ i)) →
              Lagrange.lebesgueFunction x t ≤ C * Real.log (n : ℝ)

-- Carried source audit `UM-00002505-Q001` (see the Moved/ record).

/--
Resolved true: de Boor-Pinkus prove Erdos's conjecture: for nodes a=t_0<...<t_n=b, min_i
lambda_i(t) <= lambda* (optimal Lebesgue constant) <= max_i lambda_i(t). Applied on the hull
[x_1,x_n] (Lebesgue function is affine invariant), the min over interior intervals is <=
lambda*_n <= Chebyshev-node Lebesgue constant <= (2/pi) log n + O(1) (erdosproblems 1129).
Upsilon's min also ranges over the end intervals, so it is at most that. erdosproblems.com/1130
states exactly this consequence. Lean: exists C>0, all n>=2, distinct nodes in [-1,1], sorted y
and an i with lebesgueFunction <= C log n on [z_i,z_{i+1}]; log n >= log 2 absorbs O(1).
Polarity holds. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #1130 (maintained; status proved),
https://www.erdosproblems.com/1130; C. de Boor and A. Pinkus, J. Approx. Theory 24 (1978)
289-303 (MRC Tech. Summary Report 1756, 1977, read via DTIC),
https://doi.org/10.1016/0021-9045(78)90014-X; Erdos Problems #1129,
https://www.erdosproblems.com/1129. Moved from `OpenConjectures/Combinatorics/ErdosProblem1130`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem1130Wanted
