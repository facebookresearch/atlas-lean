# The adjoint map identifies a semisimple Lie algebra with its derivations

Let $k$ be a field of characteristic $0$ and $\mathfrak g$ a finite-dimensional semisimple Lie algebra over $k$. Then every derivation of $\mathfrak g$, that is, every $k$-linear map $D \colon \mathfrak g \to \mathfrak g$ with $D([x, y]) = [D(x), y] + [x, D(y)]$ for all $x, y$, is inner: $D = \operatorname{ad} x$ for some $x \in \mathfrak g$, where $\operatorname{ad} x \colon y \mapsto [x, y]$. Consequently the map $x \mapsto \operatorname{ad} x$ is an isomorphism of Lie algebras from $\mathfrak g$ onto the Lie algebra $\operatorname{Der}_k(\mathfrak g)$ of derivations of $\mathfrak g$, with bracket $[D, D'] = D \circ D' - D' \circ D$ for derivations $D, D'$.

## Depends on

- [Lie algebra with trivial radical](semisimple-lie-algebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [The inner derivations form an ideal of the derivation algebra](inner-derivations-form-an-ideal.md)
- [Invariance of trace forms and of the Killing form](../../killing-form-associative.md)
- [The Killing form of an ideal is the restriction of the Killing form](killing-form-of-an-ideal.md)
- [Cartan's criterion for a zero solvable radical in characteristic zero](../../semisimplicity-criterion-killing.md)

## Expansion

Attach the ideal property of the orthogonal complement for an invariant form (Milne, Lemma 4.6, p. 41) as a proof prerequisite.

## Sources

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Theorem 4.22 and its proof, p. 46, under the convention of that section that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

Source: The Mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LieDerivation.IsKilling.exists_eq_ad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L108) for innerness over any field when the Lie algebra is finite-dimensional and its Killing form is nondegenerate, with [`LieAlgebra.HasTrivialRadical.instIsKilling`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L257) supplying the Killing-form hypothesis here. Milne’s theorem also states the adjoint isomorphism.
