# The formal logarithm of a normalized geometric sum after exponential substitution

For an integer $d\ge 2$ let $P_d(X)=\sum_{a=0}^{d-1}X^a$. In the formal power series ring $\mathbb Q[[Y]]$ use $\exp Y=\sum_{i\ge 0}Y^i/i!$ and $\log(1+U)=\sum_{i\ge 1}(-1)^{i-1}U^i/i$ for $U$ of constant term zero.

Write $B_j^+=B_j(1)$ for the values of the Bernoulli polynomials at one, with $B_1^+=1/2$. Their exponential generating series is $Y\exp(Y)/(\exp(Y)-1)$, with the common factor $Y$ cancelled. Then

$$
\log\!\left(\frac{P_d(\exp Y)}{d}\right)
=\sum_{j\ge 1}\frac{B_j^+}{j}(d^j-1)\frac{Y^j}{j!}.
$$

The argument of the logarithm has constant term one.

## Depends on

- [Polynomials in one variable](../../polynomial-ring.md)
- [Formal power series](../../../../../RingTheory/formal-power-series/README.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md) (`PowerSeries.logOf` at $P_d(\exp Y)/d$)
- [Bernoulli numbers and polynomials](../../../../../NumberTheory/special-numbers/bernoulli-numbers/README.md), with the value at one (`Polynomial.bernoulli_eval_one` and `bernoulli'_one` in Mathlib)

## Proof depends on

- [The chain rule for formal substitution](../../../../../RingTheory/formal-power-series/formal-differential-equations-and-cole-hopf-series/pderiv-subst.md) with inner series $P_d(\exp Y)/d-1$ and the derivative of $\log(1+Y)$ (`PowerSeries.derivative_log_mul_one_add_X` in Mathlib).
- [Units of the power series ring](../../../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md)
- The generating series for the Bernoulli numbers evaluated at one (`bernoulli'PowerSeries_mul_exp_sub_one` in Mathlib).

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locations in [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): §2.4, (2.7), pp. 6–7, and the first two displays in the proof of Theorem 3.2, p. 12, as an identity of Taylor coefficients.
