# Bijection from the extended complex plane to the complex projective line

Let $\mathbb{CP}^1 = \mathbb{P}^1(\mathbb{C})$ be the complex projective line: the nonzero vectors $(z, w) \in \mathbb{C}^2$ modulo multiplication by nonzero scalars. Write $[z:w]$ for the class of $(z, w)$.

Let $\hat{\mathbb{C}}$ be the [extended complex plane](extended-complex-plane.md). Define $\Psi : \hat{\mathbb{C}} \to \mathbb{CP}^1$ by $\Psi(z) = [z:1]$ for $z \in \mathbb{C}$ and $\Psi(\infty) = [1:0]$.

Then $\Psi$ is a bijection.

## Depends on

- [Extended complex plane](extended-complex-plane.md)

## Proof depends on

- [Points as one-dimensional subspaces](../../../LinearAlgebra/projective-spaces/projective-points-as-vector-lines/points-as-one-dimensional-subspaces.md)
- [Rescaling a representative does not change the projective point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/mk-smul-eq.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), v1.10, §1.4, p. 23, definition of $\mathbb{CP}^1$ as $(\mathbb{C}^2 \setminus \{0\})/\sim$, definition of $\Psi$, and the exercise that $\Psi$ is bijective.
- Nigel Hitchin, [*Projective Geometry*](https://people.maths.ox.ac.uk/hitchin/files/LectureNotes/Projective_geometry/Chapter_1_Projective_geometry.pdf#page=10), Oxford B3 course (2003), §2.1, pp. 4–6, for homogeneous coordinates and the unique normalization of a nonzero coordinate to $1$; §2.3, p. 10, first example (Möbius transformations), for the identification of $\mathbb{P}^1(\mathbb{C})$ with $\mathbb{C}\cup\{\infty\}$ using $[z:1]$ for $z$ and $[1:0]$ for $\infty$.
