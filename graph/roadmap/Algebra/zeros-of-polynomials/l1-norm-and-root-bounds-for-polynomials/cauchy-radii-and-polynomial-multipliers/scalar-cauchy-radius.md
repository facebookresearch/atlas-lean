# Cauchy radius of a scalar polynomial

Write $p(z)=\sum_{j=0}^n a_jz^j$ with complex coefficients and $a_n\ne0$. Suppose that at least one coefficient below degree $n$ is nonzero. The **Cauchy radius** $\rho(p)$ is the unique real number $t>0$ satisfying

$$ |a_n|t^n=\sum_{j=0}^{n-1}|a_j|t^j. $$

The positivity requirement selects the radius even if zero also solves the displayed equation.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the coefficient expansion.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), applied to each coefficient.

## Proof depends on

- [Descartes' rule of signs with parity](../../descartes-rule-of-signs/exists-sign-variations-eq-roots-count-p.md), for uniqueness of the positive root: the defining real polynomial has one sign change.

## Expansion


The [Cauchy root bound](roots-within-cauchy-radius.md) encloses every zero, and the [coefficient phase criterion](cauchy-circle-root-from-coefficient-phases.md) gives a case in which a zero attains the bound. The remaining step is to spell out how Descartes' rule gives exactly one positive solution of the defining equation even when zero is also a solution.

## Related results

- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md), a different root bound defined using the sum of coefficient moduli.

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. Locator in the author’s [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1): §1, p. 1, where the classical scalar radius is recalled.
