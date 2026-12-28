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
- For a symmetric invariant form on a finite-dimensional Lie algebra in characteristic zero, the orthogonal complement of an ideal is an ideal (Milne, Lemma 4.6). Here the ideal consists of the inner derivations and the form is the Killing form of the derivation algebra.
- [The Killing orthogonal of the inner derivations](adjoints-of-values-of-orthogonal-derivations.md), for the resulting inclusion of $\operatorname{ad}(D(x))$ in that complement.

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (5 May 2013), Chapter I, §4, section convention and 4.2, p. 40; Lemma 4.6, first assertion and proof, p. 41; Lemma 4.21, equation (35), and Theorem 4.22 and proof, p. 46. Theorem 4.22 gives both innerness and the Lie algebra isomorphism.
- Mathlib, [`LieIdeal.killingCompl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L394-L395 "LieIdeal.killingCompl") and [`LieIdeal.mem_killingCompl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L401-L403 "LieIdeal.mem_killingCompl") for the ideal and its membership condition in the Killing-form case; [`LieDerivation.lie_der_ad_eq_ad_der`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L76-L77 "LieDerivation.lie_der_ad_eq_ad_der") for the commutator with an inner derivation.
- Mathlib, [`LieAlgebra.HasTrivialRadical.instIsKilling`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L257-L258 "LieAlgebra.HasTrivialRadical.instIsKilling") for the passage from zero radical to a nonsingular Killing form under the stated hypotheses. For a finite-dimensional Lie algebra over a field with nonsingular Killing form, [`LieDerivation.IsKilling.exists_eq_ad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L108-L111 "LieDerivation.IsKilling.exists_eq_ad") gives surjectivity and [`LieDerivation.IsKilling.ad_apply_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L82-L84 "LieDerivation.IsKilling.ad_apply_eq_zero_iff") gives the zero-kernel test. These are separate results, not a single declaration of the isomorphism.
