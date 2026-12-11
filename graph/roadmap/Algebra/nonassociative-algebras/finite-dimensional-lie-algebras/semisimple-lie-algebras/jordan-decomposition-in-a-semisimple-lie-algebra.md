# Jordan decomposition in a semisimple Lie algebra

Let $k$ be an algebraically closed field of characteristic $0$ and $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$. Then every $x \in \mathfrak g$ can be written in exactly one way as $x = x_s + x_n$ with $x_s, x_n \in \mathfrak g$, $x_s$ semisimple, $x_n$ nilpotent and $[x_s, x_n] = 0$; here an element $z$ is semisimple, respectively nilpotent, when $\operatorname{ad} z \colon y \mapsto [z, y]$ is diagonalizable over $k$, respectively nilpotent. Moreover, if $y \in \mathfrak g$ satisfies $[x, y] = 0$, then $[x_s, y] = 0$ and $[x_n, y] = 0$.

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Linear map](../../../modules/linear-map.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [The adjoint map identifies a semisimple Lie algebra with its derivations](derivations-of-a-semisimple-lie-algebra-are-inner.md)

## Expansion

Attach the additive Jordan decomposition of an endomorphism and the commutation property of both its parts (Burde, Proposition 2.1.4(1,4), p. 38).

## Sources

Source: D. Burde, [*Lie algebras and representation theory*](https://homepage.univie.ac.at/Dietrich.Burde/papers/burde_70_lie_algebra_course.pdf), 2021 lecture notes ([author’s 2021 course page](https://homepage.univie.ac.at/Dietrich.Burde/lie_5.html)), §2.1, Proposition 2.1.13 and the paragraph following it, p. 41, for the unique internal parts and their adjoints. For the centralizer assertion, see Proposition 2.1.4(1,4), p. 38, applied to the faithful adjoint representation identified in §2.3, p. 49.

## Remarks

J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, Theorem 5.28, p. 55, gives a form through representations: every element of a semisimple Lie algebra over a field of characteristic $0$ has a unique Jordan decomposition in the sense of his Definition 5.27, and a decomposition is one as soon as it gives the Jordan decomposition of the endomorphism in one faithful representation.
