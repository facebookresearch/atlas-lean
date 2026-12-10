# Engel's theorem: nilpotent operators are simultaneously strictly upper triangular

Let $k$ be a field, $\mathfrak g$ a finite-dimensional [Lie algebra](lie-algebra.md) over $k$, $V$ a finite-dimensional vector space over $k$ of dimension $n$, and $\rho \colon \mathfrak g \to \mathfrak{gl}_V$ a [representation](lie-algebra-representation.md) of $\mathfrak g$ on $V$. Suppose that $\rho(x)$ is nilpotent for every $x \in \mathfrak g$: some power $\rho(x)^m$ is the zero endomorphism of $V$. Then $V$ has a basis $e_1, \dots, e_n$ such that

$$
\rho(x)(e_i) \in \operatorname{span}(e_1, \dots, e_{i-1}) \quad \text{for all } x \in \mathfrak g \text{ and } 1 \le i \le n,
$$

where the span of no vectors is $0$, so that $\rho(x)(e_1) = 0$. Equivalently, in this basis the matrix of every $\rho(x)$ is strictly upper triangular. The case $V = 0$, with the empty basis, is included.

## Remarks

The source's claims beyond the statement above. Theorem 2.8 adds that $\rho(\mathfrak g)$ is then a nilpotent Lie algebra, and Corollary 2.9 that, when $V \ne 0$, some nonzero $v \in V$ has $\rho(x)(v) = 0$ for all $x \in \mathfrak g$. The source's Corollary 2.11, that a Lie algebra whose adjoint operators are all nilpotent is nilpotent, is the page [Engel's theorem](../engel-theorem.md).

## Depends on

- [Lie algebra](lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Representation of a Lie algebra](lie-algebra-representation.md)

## Proof depends on

- [Lie subalgebra](lie-subalgebra.md), for the induction over a maximal proper subalgebra
- [Ideal of a Lie algebra](../lie-algebra-ideal.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, Theorem 2.8 and equation (22), p. 28, with the convention at the start of §2 that all Lie algebras and representations are finite-dimensional over $k$; proof on p. 29.
