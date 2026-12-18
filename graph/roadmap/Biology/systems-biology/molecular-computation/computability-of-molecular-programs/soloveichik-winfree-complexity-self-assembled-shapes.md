# Soloveichik-Winfree theorem: the tile complexity of a scaled shape equals its Kolmogorov complexity up to a logarithmic factor

The number of tile types needed to self-assemble some scaled-up copy of a shape is governed by the shape's Kolmogorov complexity, up to a logarithmic factor.

Let $S\subset\mathbb Z^2$ be a finite connected shape, and let $K_{SA}(S)$ be the minimal number of tile types of a temperature-$2$ tile system whose unique terminal assembly has the shape of $S$ scaled by some positive integer factor. Let $K(S)$ be the Kolmogorov complexity of $S$, the length of a shortest program for a fixed universal machine outputting a canonical encoding of $S$ up to translation.

**Theorem (Soloveichik and Winfree, 2007).** Under the hypotheses above, there are constants $a_1,a_2>0$ such that for every finite connected shape $S$ with $K_{SA}(S)\ge2$:

$$
a_1\,K(S)\ \le\ K_{SA}(S)\,\log K_{SA}(S)\ \le\ a_2\,K(S).
$$

Scaling is essential: without it, small tile sets cannot assemble shapes with thin features, and tile complexity is not determined by descriptional complexity.

## Depends on

None.

## Proof depends on

- [Optimality (the invariance theorem)](../../../../TheoryOfComputation/kolmogorov-complexity/exists-k-le-of-partrec.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Scaled shapes and tile complexity at arbitrary scale.
2. Upper bound: a tile set running a universal program that decodes a description of $S$ and builds it in large blocks.
3. Lower bound: a tile set of $K$ types is a description of $S$ of length $O(K\log K)$.
4. Invariance theorem of Kolmogorov complexity, making the constants independent of $S$.

## Sources

- [D. Soloveichik and E. Winfree, *Complexity of self-assembled shapes*, SIAM Journal on Computing 36(6) (2007), 1544-1569.](https://doi.org/10.1137/S0097539704446712)
