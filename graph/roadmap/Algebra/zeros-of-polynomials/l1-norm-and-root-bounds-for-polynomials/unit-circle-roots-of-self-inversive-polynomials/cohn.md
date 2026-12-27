# Cohn’s disk count for the reflected derivative

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a self-inversive complex polynomial of degree $n\ge1$. From its derivative form the polynomial

$$Q(z)=\sum_{k=1}^n k\,\overline{a_k}\,z^{n-k}.$$

For $z\ne0$ this is $z^{n-1}\overline{P'(1/\overline z)}$. The number of zeros of $P$ in the **open** unit disk equals the number of zeros of $Q$ there, counting multiplicities. This does not count zeros on the boundary.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [The symmetry across the unit circle](reciprocal-pairs.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Expansion

A good expansion links:

- a page for the identity $\omega Q(z)=nP(z)-zP'(z)$, where $\omega$ is the unimodular factor of the self-inversive polynomial $P$;
- a page for the logarithmic derivative of a complex polynomial: $F'(z)/F(z)=\sum_j 1/(z-z_j)$ over its zeros counted with multiplicity, wherever $F(z)\ne0$;
- a page for the pairing $\zeta\mapsto1/\overline\zeta$ of the zeros of a self-inversive polynomial with equal multiplicities, refining [The symmetry across the unit circle](reciprocal-pairs.md);
- a page for the bound $\operatorname{Re}\,z/(z-\zeta)<1/2$ when $|\zeta|=1$ and $|z|<1$;
- a page for the identity $\operatorname{Re}\big(z/(z-\alpha)+z/(z-1/\overline\alpha)\big)=1$ when $|z|=1$ and $0<|\alpha|<1$;
- a page for the fact that $(nP-zP')/P$ has positive real part on every circle $|z|=r$ with $r<1$ close enough to $1$;
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md) and [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md).

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, for the definition of a self-inversive polynomial, (1.2)–(1.3), p. 1, and for the polynomial $Q$, (1.8), p. 2.

The main result is derived here.
