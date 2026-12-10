# Jordan decomposition in a semisimple Lie algebra

Let $k$ be an algebraically closed field of characteristic $0$ and $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$. Then every $x \in \mathfrak g$ can be written in exactly one way as $x = x_s + x_n$ with $x_s, x_n \in \mathfrak g$, $x_s$ semisimple, $x_n$ nilpotent and $[x_s, x_n] = 0$; here an element $z$ is semisimple, respectively nilpotent, when $\operatorname{ad} z \colon y \mapsto [z, y]$ is diagonalizable over $k$, respectively nilpotent. Moreover, if $y \in \mathfrak g$ satisfies $[x, y] = 0$, then $[x_s, y] = 0$ and $[x_n, y] = 0$.

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Semisimple and nilpotent elements of a Lie algebra](semisimple-and-nilpotent-elements.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [The adjoint map identifies a semisimple Lie algebra with its derivations](derivations-of-a-semisimple-lie-algebra-are-inner.md)

## Expansion

Attach the additive Jordan decomposition of a matrix (Etingof, Proposition 16.21) and the bracket inclusion for generalized eigenspaces of an adjoint map (Lemma 19.1) as proof prerequisites.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>: §19.1, opening hypotheses on p. 93 and Proposition 19.3 (Jordan decomposition in a semisimple Lie algebra) and its proof, p. 94; the proof also uses the Jordan decomposition of a matrix, Proposition 16.21, p. 85, and Lemma 19.1, pp. 93–94.

## Remarks

J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, Theorem 5.28, p. 55, gives a form through representations: every element of a semisimple Lie algebra over a field of characteristic $0$ has a unique Jordan decomposition in the sense of his Definition 5.27, and a decomposition is one as soon as it gives the Jordan decomposition of the endomorphism in one faithful representation.
