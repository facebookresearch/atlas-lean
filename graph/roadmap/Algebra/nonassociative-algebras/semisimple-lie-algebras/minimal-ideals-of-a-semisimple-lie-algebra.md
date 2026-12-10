# Decomposition of a semisimple Lie algebra into its minimal ideals

Let $k$ be a field of characteristic $0$ and $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$. Call an ideal of $\mathfrak g$ *minimal nonzero* if it is nonzero and the only nonzero ideal of $\mathfrak g$ it contains is itself. Then $\mathfrak g$ has only finitely many minimal nonzero ideals $\mathfrak a_1, \dots, \mathfrak a_r$, and

$$
\mathfrak g = \mathfrak a_1 \times \dots \times \mathfrak a_r:
$$

$\mathfrak g$ is the direct sum of the subspaces $\mathfrak a_1, \dots, \mathfrak a_r$, and so, since $[\mathfrak a_i, \mathfrak a_j] \subseteq \mathfrak a_i \cap \mathfrak a_j = 0$ for $i \ne j$, the direct product of the Lie algebras $\mathfrak a_i$. Moreover, every ideal of $\mathfrak g$ is the direct product of those $\mathfrak a_i$ that it contains. For $\mathfrak g = 0$ the list is empty ($r = 0$).

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Ideal of a Lie algebra](../lie-algebra-ideal.md)

## Proof depends on

- [Invariance of trace forms and of the Killing form](../killing-form-associative.md)
- [The Killing form of an ideal is the restriction of the Killing form](killing-form-of-an-ideal.md)
- [Cartan's criterion for solvability](cartan-criterion-for-solvability.md)
- [Simple Lie algebra](../simple-lie-algebra.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Theorem 4.17 and its proof, pp. 44–45, with the discussion of direct sums of ideals just before it, p. 44, under the convention of that section that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

Milne notes just before the theorem (p. 44) that a minimal nonzero ideal of any Lie algebra is either commutative or simple, so that the $\mathfrak a_i$ are [simple Lie algebras](../simple-lie-algebra.md). The theorem's final sentence is [A Lie algebra is semisimple if and only if it is a product of simple Lie algebras](semisimple-iff-product-of-simple.md).

Mathlib proves that a finite-dimensional Lie algebra over a field whose Killing form is nondegenerate satisfies its condition [LieAlgebra.IsSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L105 "LieAlgebra.IsSemisimple"): its minimal nonzero ideals are non-abelian, independent, and together span it ([LieAlgebra.IsKilling.instSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Killing.lean#L75 "LieAlgebra.IsKilling.instSemisimple")).
