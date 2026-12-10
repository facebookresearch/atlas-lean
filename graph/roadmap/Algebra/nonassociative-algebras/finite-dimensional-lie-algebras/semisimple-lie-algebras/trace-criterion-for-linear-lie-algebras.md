# Cartan's trace criterion for a Lie algebra of endomorphisms

Let $k$ be a field of characteristic $0$, $V$ a finite-dimensional vector space over $k$, and $\mathfrak{gl}(V)$ the Lie algebra of $k$-linear endomorphisms of $V$ with bracket $[x, y] = x \circ y - y \circ x$. Let $\mathfrak g$ be a Lie subalgebra of $\mathfrak{gl}(V)$. If $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in \mathfrak g$, then $\mathfrak g$ is solvable.

## Depends on

- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md)
- [Lie subalgebra](../solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Engel's theorem: nilpotent operators are simultaneously strictly upper triangular](../solvable-and-nilpotent-lie-algebras/engel-strictly-upper-triangular.md)

## Expansion

Attach solvability under extension of the base field (Milne, Proposition 3.3, p. 34) and polynomial interpolation of the conjugate eigenvalues over $\mathbb C$ (Remark 1.23(b), p. 21, used in Theorem 3.17, p. 39).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §3, Theorem 3.17 (Cartan's criterion) and its proof, p. 39.

## Remarks

Milne's Corollary 3.18 (p. 39) adds that a solvable Lie subalgebra $\mathfrak g$ of $\mathfrak{gl}(V)$ has $\operatorname{tr}_V(x \circ y) = 0$ for $x \in \mathfrak g$ and $y \in [\mathfrak g, \mathfrak g]$, and that $\mathfrak g$ is solvable as soon as $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in [\mathfrak g, \mathfrak g]$. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, Lemma 17.1, p. 86, proves that $\mathfrak g$ is solvable already when $\operatorname{tr}(x y) = 0$ for $x \in [\mathfrak g, \mathfrak g]$ and $y \in \mathfrak g$, in the proof of [Cartan's criterion for solvability](cartan-criterion-for-solvability.md), after reducing to an algebraically closed field of characteristic $0$.

Mathlib proves a related statement for representations: if the trace form of a representation $M$ of a Lie algebra $L$ over an integral domain of characteristic $0$, with $M$ free and Noetherian as a module, is zero, then $M$ is nilpotent as a module over $[L, L]$ ([LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L175 "LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero")).
