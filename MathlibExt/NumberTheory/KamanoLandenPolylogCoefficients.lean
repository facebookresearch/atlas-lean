/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli

/-!
# Depth-one generalized multiple polylogarithms

For any Landen data and real weights, the coefficients of Kamano's generalized multiple
polylogarithm at the index $(1)$ can be read off from the bottom row of $g_0$. The transformation
of Landen data swaps the two bases of powers in the coefficient formula, negating the series.

## References

* Ken Kamano, *A Generalization of the Landen Connection Formula and Generalized Poly-Bernoulli
  Numbers*, INTEGERS 24 (2024), Article A77, pp. 1–12, Section 2, Equation (6) and the definition
  of transformed data before Theorem 2.
-/

open PowerSeries

namespace MetaMathlibExt

/-- **Coefficients at the index $(1)$.** For any Landen data $g$ and real weights $\beta, \gamma$,
with $(c_0, d_0)$ the bottom row of $g_0$, the coefficient of $z^n$ in
$\mathrm{Li}_{(1)}(g; (\beta, \gamma); z)$ is $(c_0^n - (-d_0)^n)/n$ for all $n \ge 0$.
For $n = 0$ the quotient is read as zero. This is Kamano's Equation (6). -/
public theorem coeff_generalizedMultiplePolylog_one (D : LandenData) (β γ : Fin D.s → ℝ) (n : ℕ) :
    coeff n (generalizedMultiplePolylog D β γ [1]) =
      (D.c₀ ^ n - (-D.d₀) ^ n) / (n : ℝ) := by
  rw [generalizedMultiplePolylog_one]
  cases n <;> simp [integralDivX, landenFormSeries, linearFractionalPoleSeries, div_neg]

/-- **Coefficients at the index $(1)$ after the Landen data transformation.** For any Landen
data $g$ and real weights $\beta, \gamma$, the coefficient of $z^n$ in
$\mathrm{Li}_{(1)}(\tilde g; (\beta, \gamma); z)$ is $((-d_0)^n - c_0^n)/n$ for all $n \ge 0$,
with the quotient read as zero at $n = 0$. The bases in Kamano's Equation (6) are interchanged. -/
public theorem coeff_generalizedMultiplePolylog_one_tilde (D : LandenData)
    (β γ : Fin D.tilde.s → ℝ) (n : ℕ) :
    coeff n (generalizedMultiplePolylog D.tilde β γ [1]) =
      ((-D.d₀) ^ n - D.c₀ ^ n) / (n : ℝ) := by
  rw [coeff_generalizedMultiplePolylog_one]
  simp only [LandenData.tilde, neg_neg]

end MetaMathlibExt
