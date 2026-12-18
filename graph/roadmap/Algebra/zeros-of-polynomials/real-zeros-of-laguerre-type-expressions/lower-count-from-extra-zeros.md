# A lower bound from extra derivative zeros

Let $p$ be a nonconstant real polynomial. Write $E(p')$ for the extra zero count of its derivative and $Z(Q[p])$ for the number of real zeros of $(p'/p)'$, counted with multiplicity and excluding poles. Then

$$
Z(Q[p])\ge\begin{cases}
E(p')+1 & \text{if }p\text{ has no real root},\\
E(p') & \text{if }p\text{ has a real root}.
\end{cases}
$$

## Depends on

- [Zero counts for derivatives of logarithmic derivatives](zero-counts-for-logarithmic-derivatives.md)
- [Extra real zeros of a polynomial derivative](extra-zeros-of-the-derivative.md)

## Proof depends on

- [Double poles at real roots of the polynomial](double-poles-at-real-roots.md)
- [Finiteness of the real critical points of the logarithmic derivative](finitely-many-real-critical-points.md)
- [Rolle's theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md), on bounded gaps, between consecutive distinct zeros of $p'/p$ and between equal values on a tail.
- [Evaluating the formal derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Root multiplicity after formal differentiation](../taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md), applied to $p'$ at each of its zeros off the roots of $p$.
- [Formal differentiation of a polynomial](../../polynomials/univariate-polynomial-arithmetic/formal-differentiation.md), for the leading terms of $p$ and $p'$ at both infinities.
- [Meromorphic Order At eval div](../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md), for the multiplicities of $p'/p$ and its derivative away from the poles.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for a repeated value on each outer tail and for a zero of $p'/p$ when $p$ has no real zero.

## Sources

- Mikhail Tyaglov, [*Distribution of Real Critical Points of Logarithmic Derivatives of Real Entire Functions*](https://depositonce.tu-berlin.de/bitstreams/9c920412-cf81-497c-83a3-1959f62fefdc/download), doctoral dissertation, Technische Universität Berlin (2009), (4.38), p. 44, Theorem 4.13, (4.61)–(4.69), pp. 48–50, and the proof of (4.80), p. 53, for the lower estimates without property A.
- Mikhail Tyaglov, [*On the number of real critical points of logarithmic derivatives and the Hawaii conjecture*](https://doi.org/10.1007/s11854-011-0011-1), *Journal d'Analyse Mathématique* **114** (2011), 1–62 (not read; unverified). Author's version [arXiv:0902.0413v3](https://arxiv.org/pdf/0902.0413v3), Theorem 3.13, (3.61) and part II, pp. 40–42; conversion of the extra counts in Theorem 3.16, case I, p. 44; proof of (4.2), p. 45, for independence of property A. Only the lower estimates are stated here.
