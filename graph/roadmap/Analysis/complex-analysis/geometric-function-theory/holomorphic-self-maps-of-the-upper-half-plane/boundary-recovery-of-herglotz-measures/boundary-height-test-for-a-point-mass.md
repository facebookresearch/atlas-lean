# Boundary height test for a point mass

For any $x\in\mathbb R$, the mass assigned to $\{x\}$ by the representing measure is

$$\mu(\{x\})=\lim_{y\downarrow0}y\,\operatorname{Im}F(x+iy).$$

There is no factor of $1/\pi$ in this limit. The formula concerns every real $x$, not just points where an unscaled boundary value of $F$ exists.

## Depends on

- [Measures from the imaginary part at positive height](measures-from-the-imaginary-part-at-positive-height.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the linear term contributes $by^2\to0$; for $0<y\le1$ the atom kernel is bounded by $(1+(w-x)^2)^{-1}$, which for fixed $x$ is bounded by a constant times $(1+w^2)^{-1}$.
- [Indicator function of a set](../../../../../Algebra/algebraic-identities/indicator-one.md): the pointwise limit of the kernel is the indicator of $\{x\}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=137), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Lemma 3.25, (3.108), p. 125, using Theorem 3.20, (3.96), p. 121.
