# The Lie algebra that lowers a maximal flag

Let $k$ be a [field](../../../rings-and-fields/field.md), $V$ a [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over $k$ of dimension $n$, and $F\colon V=V_0\supset\cdots\supset V_n=0$ a [maximal flag](maximal-flag.md). In the [Lie algebra](lie-algebra.md) $\mathfrak{gl}_V$ of endomorphisms of $V$, define the [Lie subalgebra](lie-subalgebra.md)

$$
\mathfrak n(F)=\{x\in\mathfrak{gl}_V\mid x(V_i)\subset V_{i+1}\text{ for }0\le i<n\}.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Maximal flag of a vector space](maximal-flag.md)
- [Lie algebra](lie-algebra.md)
- [Lie subalgebra](lie-subalgebra.md)

## Proof depends on

None.

## Expansion

- Prove that $[x,y]\in\mathfrak n(F)$ for all $x,y\in\mathfrak n(F)$ (stated without proof in Milne, Chapter I, §2, p. 27).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, p. 27, definition of $\mathfrak n(F)$.
