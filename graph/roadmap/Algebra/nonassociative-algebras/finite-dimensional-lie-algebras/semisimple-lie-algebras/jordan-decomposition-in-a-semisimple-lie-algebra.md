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

- [The adjoint map identifies a semisimple Lie algebra with its derivations](adjoint-isomorphism-onto-derivations.md)
- [Additive Jordan decomposition of an endomorphism over a perfect field](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/additive-jordan-decomposition-of-an-endomorphism.md)

## Expansion

- Let $V$ be a finite-dimensional vector space over a field of characteristic $0$, and write $T=T_s+T_n$ for the [additive Jordan decomposition](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/additive-jordan-decomposition-of-an-endomorphism.md) of an element $T$ of $\mathfrak{gl}(V)$, the Lie algebra of all linear maps $V\to V$. Prove that both maps $T\mapsto T_s$ and $T\mapsto T_n$ send every semisimple Lie subalgebra of $\mathfrak{gl}(V)$ into itself (Milne, 2013, Chapter I, Proposition 5.26, pp. 54–55).
- Prove that if $\alpha=\alpha_s+\alpha_n$ is the Jordan decomposition of an endomorphism $\alpha$ of a finite-dimensional vector space $V$ over a perfect field, then $\operatorname{ad}(\alpha)=\operatorname{ad}(\alpha_s)+\operatorname{ad}(\alpha_n)$ is the Jordan decomposition of $\operatorname{ad}(\alpha)\colon\operatorname{End}(V)\to\operatorname{End}(V)$ (Milne, 2013, Chapter I, Proposition 1.24, p. 21).

## Sources

Source: J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00, Chapter I, Proposition 1.22 and proof, pp. 20–21 (the endomorphism parts are polynomials in the operator); Definition 5.27 and Theorem 5.28 with proof, pp. 55–56 (the unique internal decomposition, detected by the faithful adjoint representation).

Source: J.-Y. Charbonnel and A. Moreau, [*The Index of Centralizers of Elements of Reductive Lie Algebras*](https://ems.press/content/serial-article-files/26082), Documenta Math. 15 (2010), §1.1, pp. 387–389, especially the paragraph following Conjecture 1.2 on p. 389 (the centralizer of $x$ consists of the elements centralizing both Jordan parts).

Source: D. Burde, *Lie algebras and representation theory*, 2021 lecture notes, §2.1, Proposition 2.1.4(1,4), p. 38; Proposition 2.1.13 and following paragraph, p. 41; §2.3, p. 49.

## Remarks

J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, Theorem 5.28, p. 55, gives a form through representations: every element of a semisimple Lie algebra over a field of characteristic $0$ has a unique Jordan decomposition in the sense of his Definition 5.27, and a decomposition is one as soon as it gives the Jordan decomposition of the endomorphism in one faithful representation.
