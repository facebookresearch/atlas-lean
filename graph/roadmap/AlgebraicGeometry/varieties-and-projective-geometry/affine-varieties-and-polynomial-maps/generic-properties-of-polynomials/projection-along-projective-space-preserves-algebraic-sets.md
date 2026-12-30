# Projection along projective space preserves algebraic sets

Let $n,m\ge 0$ be integers. Write $\mathbb{P}^j$ for complex projective space of
dimension $j$. Let $A$ be either $\mathbb{C}^m$ or $\mathbb{P}^m$, and let
$\pi:\mathbb{P}^n\times A\to A$ send $(x,y)$ to $y$.

**If $V$ is algebraic in $\mathbb{P}^n\times A$, then $\pi(V)$ is algebraic in $A$.**

Here an algebraic set is the common zero set of a collection of complex
polynomials in the indicated coordinates, with the following homogeneity
requirements:

- In $\mathbb{C}^m$ the coordinates are $y_1,\ldots,y_m$, with no homogeneity requirement.
- In $\mathbb{P}^m$ each polynomial must be homogeneous in $y_0,\ldots,y_m$.
- In $\mathbb{P}^n\times A$ use both the coordinates $x_0,\ldots,x_n$ and the
  coordinates of $A$. Each polynomial must be homogeneous in the $x$ variables
  and, when $A=\mathbb{P}^m$, separately homogeneous in the $y$ variables.

Homogeneity in a block of variables means that all monomials occurring in a
polynomial have the same total degree in that block. Projective coordinates
are taken from a nonzero representative of the point.

## Depends on

- [Projective space](../../degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)

## Proof depends on

- [Hilbert basis theorem](../../../../RingTheory/noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [The projective Nullstellensatz in terms of monomials](projective-nullstellensatz.md)
- [The rank of a matrix is the largest order of a nonzero minor](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Springer, 2021; read in the author's [September 2020 submitted manuscript](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), with that manuscript's numbering and page numbers: §5.3.4, Definitions 5.10, 5.12 and 5.13 and Proposition 5.12 with its proof, pp. 236–239.
- David Mumford, *Algebraic Geometry I: Complex Projective Varieties*, Springer-Verlag, 1976, Theorem 2.23, as credited by Melczer on p. 238 (not read; unverified).
