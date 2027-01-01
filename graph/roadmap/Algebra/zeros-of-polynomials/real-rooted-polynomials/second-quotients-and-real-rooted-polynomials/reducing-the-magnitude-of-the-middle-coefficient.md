# Reducing the magnitude of the middle coefficient

Fix an integer $n\ge1$, put $c=b_{2n}$, and take a real $0<\delta<1$.
Define the real polynomial

$$
F_\delta(z)=\sum_{j=0}^{2n} c^{j(2n-j)/2}z^j-(2-\delta)c^{n^2/2}z^n.
$$

Its middle coefficient is $-(1-\delta)c^{n^2/2}$ and all other coefficients
are positive. For every real $x>0$,

$$
F_\delta(x)\ge \delta c^{n^2/2} x^n.
$$

It has at most $2n-2$ real roots counted with multiplicity and hence has a
nonreal root. The minimum of $|q_k(F_\delta)|$ for $2\le k\le2n$ is exactly
$c(1-\delta)^2$, attained at $k=n+1$.

## Depends on

- [Finite thresholds for the second quotients](finite-thresholds.md)
- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Real-rooted polynomials](../is-real-rooted.md)

## Proof depends on

- [A multiple root at the even-degree threshold](even-equality.md)
- [Finite thresholds for the second quotients](finite-thresholds.md)
- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Descartes' rule of signs with parity](../../descartes-rule-of-signs/exists-sign-variations-eq-roots-count-p.md)
- [The factor theorem for a linear polynomial](../../../polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Nonconstant complex polynomials have a root](../roots-ne-zero-of-nat-degree-pos.md)

## Expansion

Pair the terms on opposite sides of the middle and apply the sign variation
bound to $F_\delta(-x)$. Check the end case $n=1$, with just one second quotient.
Compare the direction of the perturbation with §5 of the cited preprint.

## Sources

Bielenova, Nazarenko and Vishnyakova, arXiv:2207.08108v1, §5, p. 15, for the
middle-coefficient perturbation. The quantitative bounds follow by pairing terms
and tracking the three positions of the changed coefficient.
