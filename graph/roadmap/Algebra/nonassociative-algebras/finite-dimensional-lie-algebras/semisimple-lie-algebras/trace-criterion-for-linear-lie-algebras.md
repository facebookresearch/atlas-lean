# Cartan's trace criterion for a Lie algebra of endomorphisms

Let $k$ be a field of characteristic $0$, $V$ a finite-dimensional vector space over $k$, and $\mathfrak{gl}(V)$ the Lie algebra of $k$-linear endomorphisms of $V$ with bracket $[x, y] = x \circ y - y \circ x$. Let $\mathfrak g$ be a Lie subalgebra of $\mathfrak{gl}(V)$. If $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in \mathfrak g$, then $\mathfrak g$ is solvable.

## Depends on

- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md)
- [Lie subalgebra](../solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Solvability under extension of scalars](solvability-under-extension-of-scalars.md)
- [Polynomial interpolation of conjugate eigenvalues](polynomial-interpolation-of-conjugate-eigenvalues.md)
- [Engel's theorem: nilpotent operators are simultaneously strictly upper triangular](../solvable-and-nilpotent-lie-algebras/engel-strictly-upper-triangular.md)

## Expansion

- Prove that there are a [subfield](../../../rings-and-fields/subfield.md) $k_0\subseteq k$ finitely generated over $\mathbb Q$, a $k_0$-subspace $V_0\subseteq V$ with $V=k\otimes_{k_0}V_0$, and a Lie subalgebra $\mathfrak g_0\subseteq\mathfrak{gl}(V_0)$ with $\mathfrak g=k\otimes_{k_0}\mathfrak g_0$ (used without proof in Milne, Chapter I, §3, proof of Theorem 3.17, p. 39).
- Prove that a field finitely generated over $\mathbb Q$ embeds into $\mathbb C$ (stated without proof in Milne, Chapter I, §3, proof of Theorem 3.17, p. 39).
- Prove that if $k=\mathbb C$ and $x\in[\mathfrak g,\mathfrak g]$, then $[Q(x),\mathfrak g]\subseteq\mathfrak g$ for every polynomial $Q$ as in [polynomial interpolation of conjugate eigenvalues](polynomial-interpolation-of-conjugate-eigenvalues.md) with $\alpha=x$ (stated without proof in Milne, Chapter I, §3, proof of Theorem 3.17, p. 39).

## Sources

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §3, Theorem 3.17 (Cartan's criterion) and its proof, p. 39.

## Remarks

Milne's Corollary 3.18 (p. 39) adds that a solvable Lie subalgebra $\mathfrak g$ of $\mathfrak{gl}(V)$ has $\operatorname{tr}_V(x \circ y) = 0$ for $x \in \mathfrak g$ and $y \in [\mathfrak g, \mathfrak g]$, and that $\mathfrak g$ is solvable as soon as $\operatorname{tr}_V(x \circ y) = 0$ for all $x, y \in [\mathfrak g, \mathfrak g]$.

Mathlib proves a related statement for representations: if the trace form of a representation $M$ of a Lie algebra $L$ over an integral domain of characteristic $0$, with $M$ free and Noetherian as a module, is zero, then $M$ is nilpotent as a module over $[L, L]$ ([LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L175 "LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero")).
