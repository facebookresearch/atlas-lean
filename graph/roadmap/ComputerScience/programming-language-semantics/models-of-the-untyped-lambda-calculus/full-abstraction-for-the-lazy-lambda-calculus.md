# Abramsky–Ong: the lazy lambda calculus

Lazy evaluation has its own equational theory: applicative bisimilarity is contextual equivalence, the canonical domain model is adequate but not fully abstract, and a convergence test restores full abstraction.

**Theorem (Abramsky and Ong, 1993).** Let the lazy lambda calculus be the untyped calculus whose evaluation reduces a term only to weak head normal form, so that abstractions are values and $\lambda x. \Omega$ is distinguished from $\Omega$. Then: (i) applicative bisimilarity, defined coinductively by convergence to abstractions whose bodies remain related under all closed arguments, coincides with contextual equivalence; (ii) the domain $D$ with $D \cong (D \to D)_\bot$ gives a computationally adequate model of the calculus; and (iii) this model is not fully abstract, but the calculus extended with a convergence test constant does have the corresponding model as a fully abstract one.

## Expansion

A formalization needs the lazy operational semantics, applicative bisimilarity and Howe's method to prove that it is a congruence, which gives the equality with contextual equivalence. Adequacy of the lifted function-space domain model is proved by a logical relation between syntax and the domain.

Failure of full abstraction is witnessed by a pair of terms that the model separates but no context does; definability of the convergence test then repairs the gap, which requires the standard separation argument from compact elements.

Key unstated prerequisites needed before this node is ready for formalization:

- The lazy operational semantics and applicative bisimilarity, with Howe's congruence argument.
- The domain equation for the lifted function space and the adequacy logical relation.
- A separating pair of terms witnessing the failure of full abstraction, and definability of compact elements in the extended language.

## Depends on

- [Solvable terms are those with a head normal form](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/solvability-and-bohm-s-theorem/solvable-terms-are-those-with-a-head-normal-form.md)

## Proof depends on

- [Howe's theorem: applicative bisimilarity is a congruence](../../type-systems-and-lambda-calculi/normalization-and-logical-relations/howe-s-theorem-applicative-bisimilarity-is-a.md)
- [Scott's D-infinity is isomorphic to its function space](../domain-theoretic-models/scott-s-d-infinity-is-isomorphic-to-its.md)
- [Solvable terms are those with a head normal form](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/solvability-and-bohm-s-theorem/solvable-terms-are-those-with-a-head-normal-form.md)

## Sources

- S. Abramsky and C.-H. L. Ong, "Full abstraction in the lazy lambda calculus", Information and Computation 105(2), 1993, 159–267, [https://doi.org/10.1006/inco.1993.1044](https://doi.org/10.1006/inco.1993.1044) (Sections 2–6 — applicative bisimulation, the domain equation and full abstraction with convergence testing).
