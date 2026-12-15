# Engel's theorem: nilpotent operators are simultaneously strictly upper triangular

Let $k$ be a field, $\mathfrak g$ a finite-dimensional [Lie algebra](lie-algebra.md) over $k$, $V$ a finite-dimensional vector space over $k$ of dimension $n$, and $\rho \colon \mathfrak g \to \mathfrak{gl}_V$ a [representation](lie-algebra-representation.md) of $\mathfrak g$ on $V$. Suppose that $\rho(x)$ is nilpotent for every $x \in \mathfrak g$: some power $\rho(x)^m$ is the zero endomorphism of $V$. Then $V$ has a basis $e_1, \dots, e_n$ such that

$$
\rho(x)(e_i) \in \operatorname{span}(e_1, \dots, e_{i-1}) \quad \text{for all } x \in \mathfrak g \text{ and } 1 \le i \le n,
$$

where the span for $i=1$ is zero. Thus all the matrices of $\rho(x)$ in this basis are strictly upper triangular, and the image Lie algebra $\rho(\mathfrak g)$ is [nilpotent](nilpotent-lie-algebra.md). When $V=0$ the basis is empty.

## Remarks

For the criterion involving the adjoint action, see [Engel's theorem](engel-theorem.md).

## Depends on

- [Lie algebra](lie-algebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Representation of a Lie algebra](lie-algebra-representation.md)
- [Nilpotent Lie algebra](nilpotent-lie-algebra.md)

## Proof depends on

- [Lie subalgebra](lie-subalgebra.md), for the induction over a maximal proper subalgebra
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [A Lie algebra that embeds in a nilpotent Lie algebra is nilpotent](nilpotent-of-injective-hom.md), applied to the image inside the strictly upper triangular algebra
- [A common nonzero fixed vector for nilpotent operators](engel-common-fixed-vector.md)
- [The Lie algebra that lowers a maximal flag](lie-algebra-of-maximal-flag.md)
- [Nilpotence of the Lie algebra that lowers a maximal flag](nilpotent-lie-algebra-of-maximal-flag.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, Theorem 2.8 and equation (22), p. 28, with the convention at the start of §2 that all Lie algebras and representations are finite-dimensional over $k$; Corollary 2.9, p. 28, gives the common fixed vector used on successive nonzero quotients in the proof on p. 29.
