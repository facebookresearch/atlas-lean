# Elliptic divisibility sequences

Fix a Weierstrass model of an elliptic curve $E$ over a field $K$, with identity $O$. At any affine point $P\in E(K)$ the values $\psi_n(P)$ form an integer-indexed sequence, and $\psi_n(P)=0$ exactly when $[n]P=O$ (Lauter–Stange, §2, Theorem 2; see the [torsion criterion](../../../../../AlgebraicGeometry/not-yet-classified/smul-some-eq-zero-iff.md)). When $[2]P\ne O$ and $[3]P\ne O$, Definition 2 calls this sequence the elliptic divisibility sequence associated to $(E,P)$ and writes it as $W_{E,P}$.

- [Division polynomials of a Weierstrass equation](weierstrass-division-polynomials.md)
- [Elliptic divisibility sequence associated to a point](sequence-associated-to-a-point.md)
- [Odd-index division-polynomial identity](odd-index-division-polynomial.md)
- [Even-index division-polynomial identity](even-index-division-polynomial.md)
- [Evaluating an EDS term at a known index](evaluating-a-known-eds-term.md)

Over a finite field, the association and residue problems give the point $Q=[k]P$, not the minimal multiplier $k$. The first asks for $W_{E,P}(k)$; the second asks whether that value is a square. An elliptic-curve discrete logarithm solver that returns the minimal multiplier gives a solver for association: once $k$ is known, Shipsey's algorithm evaluates the term (Lauter–Stange, §4, Theorem 7 and §10, implication (1) to (2)).

- [EDS association at the minimal multiplier](association-at-the-minimal-multiplier.md)
- [EDS residue problem](eds-residue-problem.md)

## Sources

- K. E. Lauter and K. E. Stange, [*The elliptic curve discrete logarithm problem and equivalent hard problems for elliptic divisibility sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), 309–327; numbering from [arXiv:0803.0728v2](https://arxiv.org/abs/0803.0728v2).
