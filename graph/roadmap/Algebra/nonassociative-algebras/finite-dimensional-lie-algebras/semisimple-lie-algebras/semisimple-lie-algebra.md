# Semisimple Lie algebra

Let $L$ be a Lie algebra over a commutative ring $R$. It has *trivial radical* when its [radical](../solvable-and-nilpotent-lie-algebras/lie-algebra-radical.md) is zero. For a finite-dimensional Lie algebra over a field, this is the condition Etingof calls *semisimplicity*.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>: §16.1, Proposition 16.1 and Definition 16.2 (the radical) and Definition 16.3(i) (semisimplicity), p. 82, for a finite-dimensional Lie algebra over a field $k$ (p. 81).
- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Definition 4.1 and the equivalences 4.2–4.3, p. 40, for finite-dimensional Lie algebras over a field of characteristic $0$.

## Remarks

Both authors treat finite-dimensional Lie algebras over a field; unlike Etingof (§16.1, pp. 81–82), Milne restricts §4 to characteristic zero (p. 40).

The declaration for trivial radical over a commutative ring is [LieAlgebra.HasTrivialRadical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L64 "LieAlgebra.HasTrivialRadical"), not [LieAlgebra.IsSemisimple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Defs.lean#L105 "LieAlgebra.IsSemisimple"), which is formulated in terms of the minimal nonzero ideals. For the solvable-ideal formulation see [LieAlgebra.hasTrivialRadical_iff_no_solvable_ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Semisimple/Basic.lean#L69 "LieAlgebra.hasTrivialRadical_iff_no_solvable_ideals").

See also [Cartan's criterion for a zero solvable radical in characteristic zero](../../semisimplicity-criterion-killing.md).
