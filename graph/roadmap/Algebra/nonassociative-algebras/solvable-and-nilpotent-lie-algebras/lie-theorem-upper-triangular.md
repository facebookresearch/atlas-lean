# Lie's theorem: a solvable Lie algebra acts by upper triangular matrices

Let $k$ be an algebraically closed field of characteristic $0$, $\mathfrak g$ a finite-dimensional [solvable](../solvable-lie-algebra.md) [Lie algebra](lie-algebra.md) over $k$, $V$ a finite-dimensional vector space over $k$ of dimension $n$, and $\rho \colon \mathfrak g \to \mathfrak{gl}_V$ a [representation](lie-algebra-representation.md) of $\mathfrak g$ on $V$. Then $V$ has a basis $e_1, \dots, e_n$ such that

$$
\rho(x)(e_i) \in \operatorname{span}(e_1, \dots, e_i) \quad \text{for all } x \in \mathfrak g \text{ and } 1 \le i \le n.
$$

Equivalently, in this basis the matrix of every $\rho(x)$ is upper triangular. The case $V = 0$, with the empty basis, is included.

## Remarks

The source's claims beyond the statement above. Its Corollary 3.8, a common eigenvector for $\rho(\mathfrak g)$ when $V \ne 0$, is the page [Lie's theorem: a common eigenvector for a solvable Lie algebra](../../../RepresentationTheory/lie-and-topological-representations/lie-theorem.md). The source also notes (Examples 3.12 and 3.13) that the statement fails in characteristic $2$ and in every characteristic $p > 0$.

## Depends on

- [Lie algebra](lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Solvable Lie algebra](../solvable-lie-algebra.md)
- [Representation of a Lie algebra](lie-algebra-representation.md)

## Proof depends on

- [Lie's theorem: a common eigenvector for a solvable Lie algebra](../../../RepresentationTheory/lie-and-topological-representations/lie-theorem.md), applied to $V$ and then to successive quotients of $V$

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Theorem 3.7 and equation (24), p. 35, with the convention at the start of §3 that all Lie algebras and representations are finite-dimensional over $k$; proof on p. 38.
