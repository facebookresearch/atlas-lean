# Extra zeros and the change in the nonreal root count

Let $p$ be a nonconstant real polynomial. Write $N(f)$ for the number of nonreal complex roots of a nonzero polynomial $f$, counted with multiplicity. The extra zero count of $p'$ is

$$
E(p')=\begin{cases}
N(p)-N(p')-1 & \text{if }p\text{ has no real root},\\
N(p)-N(p') & \text{if }p\text{ has a real root}.
\end{cases}
$$

## Depends on

- [Zero counts for derivatives of logarithmic derivatives](zero-counts-for-logarithmic-derivatives.md)
- [Extra real zeros of a polynomial derivative](extra-zeros-of-the-derivative.md)

## Proof depends on

- [Formal differentiation of a polynomial](../../polynomials/univariate-polynomial-arithmetic/formal-differentiation.md), for $\deg p'=\deg p-1$ and $p'\ne0$ when $\deg p\ge1$ over $\mathbb R$.
- [Rolle's theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md)
- [Evaluating the formal derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Root multiplicity after formal differentiation](../taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md)
- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for the fundamental theorem of algebra.
- [Four criteria for an algebraically closed field](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md)
- [Number of roots of a split polynomial](../number-of-roots-of-a-split-polynomial.md)

## Sources

- Mikhail Tyaglov, [*Distribution of Real Critical Points of Logarithmic Derivatives of Real Entire Functions*](https://depositonce.tu-berlin.de/bitstreams/9c920412-cf81-497c-83a3-1959f62fefdc/download), doctoral dissertation, Technische Universität Berlin (2009), Theorem 2.11, (2.6)–(2.7) and footnote 2, p. 8, at $n=0$; polynomial application in the proof of Theorem 4.13, p. 48.
- Mikhail Tyaglov, [*On the number of real critical points of logarithmic derivatives and the Hawaii conjecture*](https://doi.org/10.1007/s11854-011-0011-1), *Journal d'Analyse Mathématique* **114** (2011), 1–62 (not read; unverified). Author's version [arXiv:0902.0413v3](https://arxiv.org/pdf/0902.0413v3), Theorem 1.10, (1.2), p. 5, at $n=0$ as applied to polynomials in case I of the proof of Theorem 3.16, p. 44.
- Mathlib, [`Polynomial.degree_derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L408-L419), [`Polynomial.natDegree_derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L421-L425), [`Polynomial.derivative_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L444), for the exact degree drop and nonvanishing of the derivative in positive degree.
