# A step that decreases the nonreal zero count

Let $F(z)=e^{bz}p(z)$ with $b\in\mathbb R$ and $p$ a nonconstant real polynomial. Write $N$ for the number of nonreal zeros and $Z$ for the number of real zeros, counting multiplicities and excluding poles. Put $Q[F]=(F'/F)'$. Suppose $Z(Q[F])>0$.

There is a real $s$ such that for $G(z)=e^{-sz}F(z)$ one has

$$
N(G')<N(G),\qquad
Z(Q[G])\le N(G)-N(G')+Z(Q[G']).
$$

Here $Q[G']=(G''/G')'$. The choice of $s$ is part of the assertion; the comparison is not asserted for every shift.

## Depends on

- [Zero counts for derivatives of logarithmic derivatives](zero-counts-for-logarithmic-derivatives.md)

## Proof depends on

- [Finiteness of the real critical points of the logarithmic derivative](finitely-many-real-critical-points.md)
- [Exponential shifts of the logarithmic derivative](exponential-shifts-of-the-logarithmic-derivative.md)
- [Double poles at real roots of the polynomial](double-poles-at-real-roots.md)
- [Rolle's theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md)
- [Evaluating the formal derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Extra real zeros of a polynomial derivative](extra-zeros-of-the-derivative.md), for the polynomial case of the interval counts.
- [Extra zeros and the change in the nonreal root count](extra-zeros-and-nonreal-root-counts.md)
- Tyaglov’s choice of a shift with property A (Theorem 1.25) and the comparison under that hypothesis (Theorem 3.16).

## Expansion

Separate the choice of shift at a maximal critical value from the comparison on intervals on either side of a pole. Include the unbounded intervals and both cases $b=s$ and $b\ne s$.

## Sources

- Mikhail Tyaglov, [*Distribution of Real Critical Points of Logarithmic Derivatives of Real Entire Functions*](https://depositonce.tu-berlin.de/bitstreams/9c920412-cf81-497c-83a3-1959f62fefdc/download), doctoral dissertation, Technische Universität Berlin (2009), Definitions 2.24–2.25, p. 14, Theorem 2.26 and proof, pp. 15–17, Theorem 4.16 and Remark 4.17, p. 52, and the chosen shifts in (4.81)–(4.82), p. 53.
- Mikhail Tyaglov, [*On the number of real critical points of logarithmic derivatives and the Hawaii conjecture*](https://doi.org/10.1007/s11854-011-0011-1), *Journal d'Analyse Mathématique* **114** (2011), 1–62 (not read; unverified). Author's version [arXiv:0902.0413v3](https://arxiv.org/pdf/0902.0413v3), Definitions 1.23–1.24, Theorem 1.25 and its proof, pp. 11–14; Theorem 3.16, (3.78), cases I–II, p. 44; first step of the proof of Theorem 4.1 through (4.4), p. 46.
