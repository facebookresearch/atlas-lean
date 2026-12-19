# The orthogonal complement of an ideal for an invariant form is an ideal

Let $k$ be a field of characteristic $0$, let $\mathfrak g$ be a finite-dimensional Lie algebra over $k$, and let $\mathfrak a$ be an ideal of $\mathfrak g$. Let $\beta\colon\mathfrak g\times\mathfrak g\to k$ be a symmetric $k$-bilinear form that is invariant, meaning that

$$
\beta([x,y],z)=\beta(x,[y,z])
\qquad\text{for all }x,y,z\in\mathfrak g.
$$

Define the orthogonal complement of $\mathfrak a$ by

$$
\mathfrak a^\perp
=
\{y\in\mathfrak g:\beta(a,y)=0\text{ for every }a\in\mathfrak a\}.
$$

Then $\mathfrak a^\perp$ is an ideal of $\mathfrak g$.

## Depends on

- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

None.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.6 and its proof, p. 41, under the convention of §4 (p. 40).
