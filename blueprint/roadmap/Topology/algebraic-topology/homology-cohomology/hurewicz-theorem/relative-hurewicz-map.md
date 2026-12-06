# Relative Hurewicz map

Let $n \ge 1$, let $(X, A)$ be a pair of spaces, and let $x_0 \in A$. Relative singular homology has integer coefficients. Fix a generator $\beta$ of the infinite cyclic group $H_n(D^n, S^{n-1})$ and a basepoint $s_0 \in S^{n-1}$. Represent elements of the relative homotopy group (for $n = 1$, the pointed set) $\pi_n(X, A, x_0)$ as homotopy classes of maps of triples $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$. The *relative Hurewicz map* $h\colon \pi_n(X, A, x_0) \to H_n(X, A)$ is $h([f]) = f_*(\beta)$. Here $f_*\colon H_n(D^n, S^{n-1}) \to H_n(X, A)$ is the induced map on relative singular homology, and its value depends only on the homotopy class of $f$.

## Construction

A homotopy of triples is also a homotopy of maps of pairs, so it induces the same relative homology homomorphism on the chosen generator. Thus the definition descends to the relative homotopy class.

## Depends on

- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Relative singular homology of a pair of spaces](../singular-homology/relative-homology.md)
- [Homology of a disk relative to its boundary](../singular-homology/singular-chains-and-homology/homology-disk-relative-boundary.md)
- [Maps induced on relative singular homology](../singular-homology/homology-exact-sequences/relative-homology-induced-map.md)

## Proof depends on

- [Homotopy invariance of singular homology](../singular-homology/singular-chains-and-homology/homotopy-invariance-singular-homology.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.2, relative Hurewicz map, p. 369.

## Expansion

- For a homotopy through maps of pairs, verify that the prism chain homotopy sends boundary-subspace chains to boundary-subspace chains and descends to the relative quotient. Deduce equality of the induced relative homology maps on the fixed disk generator, including the pointed-set case $n=1$.
