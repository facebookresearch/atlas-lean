# Decomposition of a semisimple Lie algebra into its minimal ideals

Let $k$ be a field of characteristic $0$ and $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$. Call an ideal of $\mathfrak g$ *minimal nonzero* if it is nonzero and the only nonzero ideal of $\mathfrak g$ it contains is itself. Its distinct minimal nonzero ideals form a finite list $\mathfrak a_1,\dots,\mathfrak a_r$, with

$$
\mathfrak g = \mathfrak a_1 \times \dots \times \mathfrak a_r.
$$

This is an internal direct product of Lie ideals. Each ideal $I$ of $\mathfrak g$ is itself the internal product of exactly those factors $\mathfrak a_i$ contained in $I$. When $\mathfrak g=0$, the product is empty.

## Depends on

- [Lie algebra with trivial radical](semisimple-lie-algebra.md)
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Invariance of trace forms and of the Killing form](../../killing-form-associative.md)
- [The Killing form of an ideal is the restriction of the Killing form](killing-form-of-an-ideal.md)
- [Cartan's criterion for solvability](cartan-criterion-for-solvability.md)
- [Simple Lie algebra](../../simple-lie-algebra.md)
- [Cartan's criterion for a zero solvable radical in characteristic zero](../../semisimplicity-criterion-killing.md)

## Expansion

Attach the ideal property of the orthogonal complement for an invariant form (Milne, Lemma 4.6, p. 41) as a proof prerequisite.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Theorem 4.17 and its proof, pp. 44–45, with the discussion of direct sums of ideals just before it, p. 44, under the convention of that section that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

In the finite-dimensional, characteristic-zero setting of §4, Milne observes on p. 44 that the minimal nonzero ideals of a semisimple Lie algebra are [simple Lie algebras](../../simple-lie-algebra.md). The theorem's final sentence is [Characterization of semisimplicity by finite products of simple factors](semisimple-iff-product-of-simple.md).

Mathlib proves that a finite-dimensional Lie algebra over a field whose Killing form is nondegenerate satisfies its condition [LieAlgebra.IsSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L105 "LieAlgebra.IsSemisimple"): its minimal nonzero ideals are non-abelian, independent, and together span it ([LieAlgebra.IsKilling.instSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Killing.lean#L75 "LieAlgebra.IsKilling.instSemisimple")).
