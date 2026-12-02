/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.BridgemanPellNegativeSeries
public import MathlibExt.NumberTheory.BridgemanPellPositiveSeries
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.RogersDilogHoorfarQiSeries
public import MathlibExt.NumberTheory.RogersDilogLucasUSeries
public import MathlibExt.NumberTheory.SanfordCoupledRecurrence
public import MathlibExt.NumberTheory.SanfordSymmetricSeries

/-!
# Rogers dilogarithm series of Hoorfar--Qi, Bridgeman, and Sanford

Statement-only targets from Chance Sanford, *A Dilogarithm Series and a Generalization of a
Theorem of Bridgeman*, INTEGERS 25 (2025), Article A52 (texts checked against
arXiv:2410.21619v2). Each statement writes the Rogers dilogarithm inline as
`L x = ∑_{n ≥ 1} xⁿ/n² + (log x · log (1 - x))/2`; on `[0, 1]` this is the paper's `L`, including
`L 0 = 0` and `L 1 = π²/6` (Lean's `log 0 = 0`), and every argument below lies in `[0, 1]`.
-/

open Real

namespace MetaMathlibExt

@[expose] public section


/-- **Sanford's Lucas-sequence dilogarithm series for $Q < 0$.** Write
$L(x) = \sum_{m \ge 1} x^m/m^2 + \frac{1}{2} \log x \log(1 - x)$ for the Rogers dilogarithm on
$[0, 1]$ (with $\log 0 = 0$). Let $(P, Q)$ be Lucas sequence parameters with $P > 0$ and $Q < 0$,
let $U = U(P, Q)$ be the Lucas sequence and $V = V(P, Q)$ its companion, and put $D = P^2 - 4Q$
and $\alpha = (P + \sqrt{D})/2$. Then for every odd natural number $k$,
$$
\sum_{n \ge 1} L\left(-\frac{V_k^2 Q^{k(2n-1)}}{D\,U_{2kn}^2}\right) +
\sum_{n \ge 1} L\left(\frac{V_k^2 Q^{2kn}}{V_{k(2n+1)}^2}\right) =
L\left(-\frac{Q^k}{\alpha^{2k}}\right).
$$

Source: Chance Sanford, *A Dilogarithm Series and a Generalization of a Theorem of Bridgeman*,
INTEGERS 25 (2025), Article A52, Theorem 5 (9) (`integers-2025-A52-thm-5`). -/
public theorem_wanted rogersDilog_lucasUV_series_of_neg (params : LucasSequenceParams)
    (hP : 0 < params.p) (hQ : params.q < 0) {k : ℕ} (hk : Odd k) :
    let L : ℝ → ℝ := fun x => (∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + log x * log (1 - x) / 2
    let D : ℤ := params.p ^ 2 - 4 * params.q
    let α : ℝ := (params.p + √(D : ℝ)) / 2
    ∑' n : ℕ, L (-(lucasV params k : ℝ) ^ 2 * (params.q : ℝ) ^ (k * (2 * n + 1)) /
        ((D : ℝ) * (lucasU params (2 * k * (n + 1)) : ℝ) ^ 2)) +
      ∑' n : ℕ, L ((lucasV params k : ℝ) ^ 2 * (params.q : ℝ) ^ (2 * k * (n + 1)) /
        (lucasV params (k * (2 * n + 3)) : ℝ) ^ 2) =
      L (-(params.q : ℝ) ^ k / α ^ (2 * k))

end

end MetaMathlibExt
