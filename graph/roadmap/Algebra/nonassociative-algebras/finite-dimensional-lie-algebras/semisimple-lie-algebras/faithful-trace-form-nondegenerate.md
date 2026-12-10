# The trace form of a faithful representation of a semisimple Lie algebra is nondegenerate

Let $k$ be a field of characteristic $0$, $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$, and $\rho \colon \mathfrak g \to \mathfrak{gl}(V)$ a faithful representation of $\mathfrak g$ on a finite-dimensional vector space $V$ over $k$, that is, $\rho$ is injective. Then the trace form $B_V(x, y) = \operatorname{tr}_V(\rho(x) \circ \rho(y))$ is nondegenerate: the only $x \in \mathfrak g$ with $B_V(x, y) = 0$ for all $y \in \mathfrak g$ is $x = 0$.

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Trace form of a representation of a Lie algebra](trace-form.md)
- [Representation of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-representation.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Invariance of trace forms and of the Killing form](../../killing-form-associative.md)
- [Cartan's trace criterion for a Lie algebra of endomorphisms](trace-criterion-for-linear-lie-algebras.md)

## Expansion

Attach the ideal property of the orthogonal complement for an invariant form (Milne, Lemma 4.6, p. 41) as a proof prerequisite.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Proposition 4.8 and its proof, p. 42, under the convention of that section that all Lie algebras and representations are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

For the adjoint representation, which is faithful when $\mathfrak g$ is semisimple, this gives the nondegeneracy of the Killing form; Milne uses this argument for nonzero $\mathfrak g$ in Theorem 4.13, p. 43. Over a field of characteristic $0$ that half of Cartan's criterion is also a case of [Cartan's criterion for a zero solvable radical in characteristic zero](../../semisimplicity-criterion-killing.md).
