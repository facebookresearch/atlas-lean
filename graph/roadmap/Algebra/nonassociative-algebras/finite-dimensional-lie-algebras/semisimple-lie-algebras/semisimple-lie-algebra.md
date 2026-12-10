# Semisimple Lie algebra

Let $\mathfrak g$ be a finite-dimensional Lie algebra over a field $k$. Then $\mathfrak g$ is *semisimple* if $0$ is its only solvable ideal; equivalently, its radical $\operatorname{rad}(\mathfrak g)$ is $0$.

## Depends on

- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Solvable Lie algebra](../../solvable-lie-algebra.md)
- [Radical of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-radical.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Sources

- P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>: §16.1, Proposition 16.1 and Definition 16.2 (the radical) and Definition 16.3(i) (semisimplicity), p. 82, for a finite-dimensional Lie algebra over a field $k$ (p. 81).

## Remarks

J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, works with finite-dimensional Lie algebras over a field of characteristic $0$ in Chapter I, §4 (p. 40). His Definition 4.1 (p. 40) calls $\mathfrak g$ semisimple when its only commutative ideal is $0$, and his statements 4.2 and 4.3 (p. 40) show that this holds exactly when the radical is $0$, that is, exactly when every solvable ideal is $0$. Over a field of characteristic $0$ the two definitions therefore agree. Milne also notes (p. 40) that the zero Lie algebra is semisimple and that no Lie algebra of dimension $1$ or $2$ is.

A criterion for semisimplicity through the Killing form is [Cartan's criterion for a zero solvable radical in characteristic zero](../../semisimplicity-criterion-killing.md).

Mathlib calls a Lie algebra over a commutative ring whose radical, the supremum of its solvable ideals, is $0$ a Lie algebra with trivial radical: [LieAlgebra.HasTrivialRadical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L64 "LieAlgebra.HasTrivialRadical"). It reserves the name semisimple for another condition, that the minimal nonzero ideals are non-abelian, independent and together span the Lie algebra: [LieAlgebra.IsSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L105 "LieAlgebra.IsSemisimple").
