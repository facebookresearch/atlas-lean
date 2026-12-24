# Models of covers of the projective line with small vertical branch locus

This node is still to be broken down. Let $K$ be a number field and $Y$ a smooth projective
geometrically connected curve over $K$. For every finite morphism $\pi_K \colon Y \to
\mathbb{P}^1_K$ there is a number field $L \supseteq K$ such that:

- the normalization $\pi \colon \mathcal{Y} \to \mathbb{P}^1_{\mathcal{O}_L}$ of
  $\mathbb{P}^1_{\mathcal{O}_L}$ in the function field of $Y_L$ is finite, flat and surjective;
- the minimal resolution of singularities $\psi \colon \mathcal{Y}' \to \mathcal{Y}$ is
  semistable over $\mathcal{O}_L$;
- each irreducible component of the vertical part of the branch locus of $\pi$ has characteristic
  at most $\deg \pi$, the characteristic of a prime divisor $D$ of $\mathbb{P}^1_{\mathcal{O}_L}$
  being the residue characteristic of the local ring at its generic point.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Flat morphism of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Vertical prime divisors on a regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)

## Proof depends on

- [Semistable resolution of a model after extending the number field](semistable-resolution-after-base-change.md)
- [Flatness of finite maps from normal to regular surfaces](flatness-of-finite-covers-of-regular-surfaces.md)
- [Unramifiedness at vertical divisors of large residue characteristic](unramified-at-large-vertical-primes.md)

## Expansion

The remaining inputs are the finiteness and surjectivity of the normalization map, geometric
connectedness of the model's fibres, compatibility of normalization with finite base change
followed by renormalization, and reducedness of the fibres of a normal model whose minimal
resolution is semistable.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Proposition 4.3.1 and Theorem 4.3.2, p. 118.
- Q. Liu, *Stable reduction of finite covers of curves*, Compos. Math. 142 (2006), 101–118,
  Corollary 2.8, as cited by Javanpeykar, p. 118 (not read here).
