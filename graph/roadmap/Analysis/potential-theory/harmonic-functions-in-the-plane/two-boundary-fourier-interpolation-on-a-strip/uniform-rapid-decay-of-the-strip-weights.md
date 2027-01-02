# Uniform rapid decay of the strip weights away from their boundary lines

Fix $b>0$ and $0<\varepsilon<b$. Write $L(k,y)$ and $R(k,y)$ for the weights of the lower and upper Dirichlet data at frequency $k=|\xi|>0$ and height $0\le y\le b$. For every integer $m\ge 0$,

$$
\lim_{k\to\infty}\sup_{\varepsilon\le y\le b} k^m |L(k,y)|=0,
\qquad
\lim_{k\to\infty}\sup_{0\le y\le b-\varepsilon} k^m |R(k,y)|=0.
$$

Neither limit asserts decay on the line carrying the corresponding datum.

## Depends on

- [Uniform boundedness of the two strip weights](uniform-boundedness-of-the-two-strip-weights.md): the formulas for $L$ and $R$ and boundedness over the height interval for each $k>0$.

## Proof depends on

- The exponential formula for real hyperbolic sine and monotonicity of the exponential (`Real.sinh_eq` and `Real.exp_le_exp`).
- [Real hyperbolic sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-hyperbolic-sine.md)
- [Exponential decay against real powers](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/exponential-decay-against-real-powers.md) (`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`).
- [Real power with a natural exponent](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md)
- [Uniform convergence as convergence of the supremum errors](../../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/tendsto-uniformly-on-iff-tendsto-sup-nor.md): the frequency tends to infinity through positive real values.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, 7 June 2021 snapshot (preface, p. v; PDF © 2026), §5.3.5, p. 202, (5.3.31) and the observation immediately before Problem 5.3.1. The two limits spell out rapid decay on the respective height ranges. The text gives neither a pointwise exponential majorant nor a factorial estimate.
- Mathlib, [real hyperbolic sine in terms of exponentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L749-L750), [order comparison for real exponentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L312-L313) and [the scalar limit for a real power times a decaying exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L140-L143).
