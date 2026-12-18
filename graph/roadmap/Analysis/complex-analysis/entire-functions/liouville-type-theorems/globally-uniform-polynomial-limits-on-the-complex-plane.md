# Globally uniform polynomial limits on the complex plane

Suppose a sequence of complex polynomials $(P_n)$ converges uniformly on all of $\mathbb C$ to $f:\mathbb C\to\mathbb C$. Then some index $N$ has the following property: for all $n,m\ge N$, the polynomial $P_n-P_m$ is constant. In particular, the limit is $P_N$ plus a constant. The conclusion does not say the polynomials themselves are eventually equal.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): here the coefficients are complex, and a constant polynomial may be zero.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform convergence means $\sup_{z\in\mathbb C}|P_n(z)-f(z)|\to0$, with the supremum over the whole plane rather than over each compact set separately.

## Proof depends on

- [Extended supremum norm on a set](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/sup-norm-on.md): choose $N$ so that $|P_n(z)-f(z)|<1/2$ for every $n\ge N$ and every $z$. The triangle inequality gives $|P_n(z)-P_m(z)|<1$ for all $z$ whenever $n,m\ge N$. This bounds the differences even when the individual polynomials are unbounded.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): if $Q=P_n-P_m$ had degree $d\ge1$ with leading coefficient $a_d\ne0$, its finite expansion would give $Q(t)/t^d\to a_d$ as real $t\to+\infty$, contradicting boundedness. Thus each difference is constant. In particular, $P_n(z)-P_N(z)=P_n(0)-P_N(0)$ for $n\ge N$. Passing to the limit gives $f(z)=P_N(z)+f(0)-P_N(0)$.

## Related topics

- [An entire function of sublinear growth is constant](exists-const-of-differentiable-of-tendst.md): the bounded differences are also constant by Liouville’s theorem; no growth bound on $f$ is needed.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=209), v1.10 (November 5, 2026), §9.1. The eventual constancy of the differences and the description of the limit are posed as an exercise in Exercise 9.1.4, printed p. 209.
