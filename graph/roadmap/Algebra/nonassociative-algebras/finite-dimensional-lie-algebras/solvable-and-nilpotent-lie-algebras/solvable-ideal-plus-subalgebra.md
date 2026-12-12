# The sum of a solvable ideal and a solvable subalgebra is solvable

Let $k$ be a field, $\mathfrak g$ a finite-dimensional [Lie algebra](lie-algebra.md) over $k$, $\mathfrak n$ an [ideal](../../lie-algebra-ideal.md) of $\mathfrak g$ and $\mathfrak h$ a [Lie subalgebra](lie-subalgebra.md) of $\mathfrak g$. If $\mathfrak n$ and $\mathfrak h$ are both [solvable](solvable-lie-algebra.md), then the Lie subalgebra $\mathfrak h + \mathfrak n = \{ y + z : y \in \mathfrak h, z \in \mathfrak n \}$ of $\mathfrak g$ is solvable.

## Expansion

Statement prerequisites:

- [Lie algebra](lie-algebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Lie subalgebra](lie-subalgebra.md)
- [Solvable Lie algebra](solvable-lie-algebra.md)

Proof prerequisites:

- [Quotient of a Lie algebra by an ideal](quotient-lie-algebra.md), for the two quotient algebras; their isomorphism is Milne, Proposition 1.14 (p. 15).
- [The image of a solvable Lie algebra under a surjective homomorphism is solvable](solvable-image.md), for the solvability of $\mathfrak h/(\mathfrak h \cap \mathfrak n)$
- [An extension of a solvable Lie algebra by a solvable ideal is solvable](solvable-extension.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Proposition 3.4(c), p. 34, with the convention at the start of §3 that all Lie algebras are finite-dimensional over $k$, and Proposition 1.14, p. 15, for $\mathfrak h + \mathfrak n$ being a Lie subalgebra.
