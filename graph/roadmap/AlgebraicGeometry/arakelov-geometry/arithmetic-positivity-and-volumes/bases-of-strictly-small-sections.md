# Bases of strictly small sections with a fixed twist

Let $X$ be an irreducible variety over $\mathbb Q$. Let $\bar L,\bar M$ be adelic metrized line bundles on $X$:
the metrics are invariant at each place and come from a common projective model away from finitely many primes.
Assume $\bar L$ is semiample metrized at each place. On every irreducible subvariety $Y$, including $X$ itself,
assume some positive power of $L|_Y$ has a nonzero strictly effective section. This means that its sup norm is
at most $1$ at each finite place and strictly less than $1$ at infinity. The power may depend on $Y$.

For all sufficiently large integers $n$, the lattice

$$\{u\in H^0(X,L^{\otimes n}\otimes M):\|u\|_{p,\sup}\le1\text{ for every prime }p\}$$

has a $\mathbb Z$-basis whose elements have sup norm strictly less than $1$ at infinity. The threshold may depend
on the fixed twist $M$.

The subgroup line in (4.2), p. 202, prints $<1$ at finite places. The convention here follows the lattice in
(4.3), p. 203, and the definition of strict effectiveness in (4.2), p. 202, both of which use $\le1$ there.
A rational number of norm strictly less than $1$ at every prime and at most $1$ at infinity is zero.

## Depends on

- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Semiample metric on an ample line bundle](semiample-metric-on-an-ample-line-bundle.md)
- [Global norm on a rational vector space](global-norm-on-a-rational-vector-space.md)
- [Full-rank and basis radii of a lattice](full-rank-and-basis-radii.md)
- [Adelic section norms for powers with a fixed twist](section-sup-norms-for-a-fixed-twist.md)

## Proof depends on

- [Local extension of prescribed products of sections](local-extension-of-prescribed-products.md)
- [Full-rank radius in a two-step filtration](full-rank-radius-in-a-two-step-filtration.md)
- [Small elements of normed lattices](small-elements-of-normed-lattices.md)
- [Exponential decay after clearing finite-place bounds](exponential-decay-after-clearing-finite-place-bounds.md)

## Expansion

Check the source for the adelic norms and the finite-place inequalities. Prove the comparison $\lambda(V)\le\mu(V)\le(\dim_{\mathbb Q}V)\lambda(V)$ in (4.3.1) and the full filtration estimate with exceptional primes in (4.4). Separate the induction on subvarieties and the sheaf filtration in (4.5) from the bounds on inclusions and quotient minima in (4.6)–(4.7). For each fixed twist, verify the decay and growth hypotheses of the final estimate; it does not supply those bounds.

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (4.1)–(4.3), pp. 202–203, including the formulation of Theorem (4.2) in terms of the basis radius on p. 203; (4.4)–(4.7), pp. 203–207.
