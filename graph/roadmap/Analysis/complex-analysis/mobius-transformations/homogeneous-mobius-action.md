# A Möbius transformation acts by its matrix in homogeneous coordinates

Let $f$ be the [Möbius transformation of the extended complex plane](mobius-transformation-of-the-extended-plane.md) with coefficient matrix

$$
M=\begin{bmatrix}a&b\\c&d\end{bmatrix},\qquad a,b,c,d\in\mathbb C,\quad ad-bc\ne 0.
$$

Write $[z:w]$ for the point of the complex projective line $\mathbb{CP}^1$ represented by a nonzero pair $(z,w)\in\mathbb C^2$ up to nonzero complex scaling. Let $\Psi:\mathbb C\cup\{\infty\}\to\mathbb{CP}^1$ be the [bijection](extended-plane-to-projective-line-bijection.md) given by $\Psi(t)=[t:1]$ for $t\in\mathbb C$ and $\Psi(\infty)=[1:0]$.

Conjugating $f$ by $\Psi$ gives the map induced by $M$ on the projective line. For every $[z:w]\in\mathbb{CP}^1$, including $w=0$,

$$
(\Psi\circ f\circ\Psi^{-1})([z:w])
=\left[M\begin{bmatrix}z\\w\end{bmatrix}\right]
=[az+bw:cz+dw].
$$

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)
- [Bijection from the extended complex plane to the complex projective line](extended-plane-to-projective-line-bijection.md)
- [Map of projective spaces induced by a semilinear map](../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/map-of-projective-spaces-induced-by-a-semilinear-map.md)

## Proof depends on

- [Projective coordinates of a Möbius image at a finite input](mobius-images-of-finite-points.md)
- [Bijection from the extended complex plane to the complex projective line](extended-plane-to-projective-line-bijection.md)
- [Rescaling a representative does not change the projective point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/mk-smul-eq.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), version 1.10 (5 November 2026), §1.4, p. 21 (extension of the map), pp. 22–23 (projective coordinates and $\Psi$), p. 23 (the display for $\Psi\circ f\circ\Psi^{-1}$ and the following paragraph, including $w=0$), and p. 24 (commutative diagram).
