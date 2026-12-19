# A common nonzero fixed vector for nilpotent operators

Let $k$ be a [field](../../../rings-and-fields/field.md), $\mathfrak g$ a [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) [Lie algebra](lie-algebra.md) over $k$, $V$ a nonzero [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over $k$, and $\rho\colon\mathfrak g\to\mathfrak{gl}_V$ a [representation](lie-algebra-representation.md), where $\mathfrak{gl}_V$ is the Lie algebra of endomorphisms of $V$. Suppose that for each $x\in\mathfrak g$ there is a positive integer $m$ such that $\rho(x)^m=0$. Then there exists $v\in V$ such that $v\ne 0$ and

$$
\rho(x)(v)=0\quad\text{for every }x\in\mathfrak g.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](lie-algebra.md)
- [Representation of a Lie algebra](lie-algebra-representation.md)

## Proof depends on

- [Lie subalgebra](lie-subalgebra.md)
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)

## Expansion

- Prove that a maximal proper Lie subalgebra $\mathfrak h$ of a Lie subalgebra $\mathfrak g\subset\mathfrak{gl}_V$ of nilpotent endomorphisms is an [ideal](../../lie-algebra-ideal.md) of $\mathfrak g$ (not covered in Milne, Chapter I, §2, “Proof of Engel's Theorem”, p. 29).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, Corollary 2.9, p. 28, and its proof, p. 29; finite-dimensional convention at the start of §2.
