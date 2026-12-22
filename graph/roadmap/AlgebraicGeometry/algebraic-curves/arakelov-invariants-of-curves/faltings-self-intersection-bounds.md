# Faltings' bounds for the self-intersection of the dualizing sheaf

This node is still to be broken down. Let $X$ be a smooth projective connected curve over
$\overline{\mathbb{Q}}$ of genus $g \ge 1$, with self-intersection of the dualizing sheaf $e(X)$
and height function $h$ on $X(\overline{\mathbb{Q}})$
([Arakelov invariants](arakelov-invariants-of-a-curve.md)). Then $e(X) \ge 0$, and for every
$b \in X(\overline{\mathbb{Q}})$,

$$e(X) \le 4g(g - 1) \, h(b).$$

## Depends on

- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Arakelov metrics](arakelov-green-function-proof/arakelov-metrics.md), for the curvature of the
  metrics on the relative dualizing sheaf $\omega$ and the line bundle of a section $P$.
- [Admissible Hermitian line bundles and Arakelov divisors](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/admissible-hermitian-line-bundle-on-arithmetic-surface.md),
  for the identification of admissible line bundles with divisor classes.
- [Invariance under linear equivalence](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md),
  for the symmetric bilinear pairing on these classes.
- [Arithmetic adjunction](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/faltings-adjunction-formula.md),
  for $(P,P) = -(P,\omega)$.
- [Faltings' arithmetic Hodge index theorem](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/faltings-hodge-index-theorem.md),
  for nonpositive self-intersection in generic degree zero.
- [Arithmetic Hilbert–Samuel formula for nef hermitian line bundles](../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-volumes/arithmetic-hilbert-samuel-formula-for-nef-hermitian-line-bundles.md),
  for nonnegative self-intersection of a nef hermitian line bundle on an arithmetic surface.
- [Compatibility of the two intersection pairings](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/neron-tate-heights-and-faltings-theory/gillet-soule-bridge-to-arithmetic-surfaces.md),
  for equality of the Gillet–Soulé and Arakelov intersection numbers of admissible line bundles.

## Expansion

- Existence over the ring of integers of a number field of a semistable minimal regular model
  of $X$ on which $b$ extends to a section $P$.
- The degree $2g-2$ of the relative dualizing sheaf $\omega$ on the generic fibre.
- Arithmetic nefness of $\omega$ with its Arakelov metrics on such a model.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, proofs of Proposition 2.4.8 and Theorem 2.4.1, p. 103, and proof of Theorem 1.1.1
  in §4.6, p. 123.
- G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. (2) 119 (1984), 387–424, Theorem
  5, as cited by Javanpeykar, pp. 103 and 123 (not read here).
