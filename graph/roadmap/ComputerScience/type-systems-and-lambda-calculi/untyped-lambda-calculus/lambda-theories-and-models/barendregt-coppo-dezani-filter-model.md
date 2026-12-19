# Barendregt–Coppo–Dezani filter model

Filters of intersection types form a reflexive domain: the filter of types derivable for a term is its meaning, and type assignment is both sound and complete for that model.

**Theorem (Barendregt, Coppo and Dezani-Ciancaglini, 1983).** Let $\mathbb{T}$ be the set of intersection types built from a universal type $\omega$, arrow and intersection, preordered by the usual subtyping relation $\le$, and let $\mathcal{F}$ be the set of filters of $\mathbb{T}$, that is, nonempty upward-closed subsets closed under finite intersections, ordered by inclusion. Then $\mathcal{F}$ is an algebraic lattice, the maps $F \mapsto \lambda G.\,\{\beta : \exists \alpha \in G,\ \alpha \to \beta \in F\}$ and its right adjoint exhibit $\mathcal{F}$ as a reflexive object with $[\mathcal{F} \to \mathcal{F}]$ a retract of $\mathcal{F}$, and the interpretation of a term in the induced lambda model satisfies, for every environment $\rho$ assigning filters to variables and the corresponding basis $\Gamma_\rho$,

$$
\llbracket M \rrbracket_\rho \;=\; \{\alpha \in \mathbb{T} : \Gamma_\rho \vdash M : \alpha\}.
$$

Hence type assignment in the system with $\omega$ is complete: $\Gamma \vdash M : \alpha$ holds if and only if the inequality it expresses holds in every filter model of the corresponding type preorder.

## Expansion

Formalizing the model needs the intersection type preorder with its subtyping rules, the definition of filters and the proof that they form an algebraic lattice whose compact elements are the principal filters. The reflexivity proof amounts to checking that application and abstraction defined on filters are monotone, mutually inverse up to the retraction, and satisfy the beta rule, which reduces to the generation (inversion) lemma for intersection type assignment.

The identification of the interpretation with the set of derivable types is then an induction on the term, with the abstraction case using the generation lemma and the application case using the arrow elimination rule. Completeness of type assignment follows because the term model of filters is itself a model of the type theory.

Key unstated prerequisites needed before this node is ready for formalization:

- Filters of a preordered type algebra and the proof that they form an algebraic lattice.
- The generation (inversion) lemma for intersection type assignment with the universal type.
- The notion of a reflexive object and of the lambda model induced by a retraction of the function space.

## Depends on

- [The intersection type system DΩ](../intersection-types/intersection-type-system-d-omega.md)
- [Denotation of an untyped λ-term in the graph model](../../../programming-language-semantics/models-of-the-untyped-lambda-calculus/denote.md)

## Proof depends on

- [The intersection type system DΩ](../intersection-types/intersection-type-system-d-omega.md)
- [Solvable terms are the terms typable with a non-trivial intersection type](../intersection-types/solvable-terms-are-typable-in-d-omega.md)
- [Denotation of an untyped λ-term in the graph model](../../../programming-language-semantics/models-of-the-untyped-lambda-calculus/denote.md)

## Sources

- H. Barendregt, M. Coppo and M. Dezani-Ciancaglini, A filter lambda model and the completeness of type assignment, Journal of Symbolic Logic 48(4) (1983), 931–940, [https://doi.org/10.2307/2273659](https://doi.org/10.2307/2273659) (main theorems).
