# Cartan's trace criterion for a Lie algebra of endomorphisms

Let $k$ be a field of characteristic $0$, $V$ a finite-dimensional vector space over $k$, and $\mathfrak{gl}(V)$ the Lie algebra of $k$-linear endomorphisms of $V$ with bracket $[x, y] = x \circ y - y \circ x$. Let $\mathfrak g$ be a Lie subalgebra of $\mathfrak{gl}(V)$. If $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in \mathfrak g$, then $\mathfrak g$ is solvable.

## Depends on

- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md)
- [Lie subalgebra](../solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

Milne's argument via $\mathbb C$ uses:

- [Solvability under extension of scalars](solvability-under-extension-of-scalars.md)
- [Polynomial interpolation of conjugate eigenvalues](polynomial-interpolation-of-conjugate-eigenvalues.md)

An alternative uses the inclusion $\mathfrak g\hookrightarrow\mathfrak{gl}(V)$ over $k$ itself. It avoids both the reduction to a field finitely generated over $\mathbb Q$ and the embedding of that field into $\mathbb C$. It also avoids the assertion $[Q(x),\mathfrak g]\subseteq\mathfrak g$ for $x\in[\mathfrak g,\mathfrak g]$ and Milne's conjugate interpolation polynomial $Q$.

- [Representation of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-representation.md)
- [Trace form of a representation of a Lie algebra](trace-form.md)
- [A zero trace form forces the derived algebra to act nilpotently](zero-trace-form-nilpotent-derived-action.md)

Both routes use the following for $[\mathfrak g,\mathfrak g]$:

- [Engel's theorem: nilpotent operators are simultaneously strictly upper triangular](../solvable-and-nilpotent-lie-algebras/engel-strictly-upper-triangular.md)
- [Every nilpotent Lie ring is solvable](../solvable-and-nilpotent-lie-algebras/nilpotent-implies-solvable.md)

## Sources

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §3, Theorem 3.17 (Cartan's criterion) and its proof, p. 39.

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L175-L193) for the derived action over the original scalars, with [the argument using linear functionals on the rational span of the eigenvalues of the semisimple part](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L74-L172) over an algebraically closed field, and [`LieModule.isNilpotent_toEnd_of_isNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L326) for the individual operators.

Source: [J. S. Milne](https://www.jmilne.org/math/), *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (5 May 2013), Chapter I, Theorem 2.8, p. 28, Proposition 3.2, p. 34, and the proof of Theorem 3.17, p. 39, for the passage from nilpotent operators in the derived algebra to solvability of $\mathfrak g$.

## Remarks

Milne's Corollary 3.18 (p. 39) adds that a solvable Lie subalgebra $\mathfrak g$ of $\mathfrak{gl}(V)$ has $\operatorname{tr}_V(x \circ y) = 0$ for $x \in \mathfrak g$ and $y \in [\mathfrak g, \mathfrak g]$, and that $\mathfrak g$ is solvable as soon as $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in [\mathfrak g, \mathfrak g]$.

Mathlib proves a related statement for representations: if the trace form of a representation $M$ of a Lie algebra $L$ over an integral domain of characteristic $0$, with $M$ free and Noetherian as a module, is zero, then $M$ is nilpotent as a module over $[L, L]$ ([LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L175 "LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero")).
