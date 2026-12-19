# Hofmann–Streicher: the groupoid model refutes uniqueness of identity proofs

Interpreting types as groupoids and identity proofs as isomorphisms gives a model of intensional type theory where two proofs of the same identity may differ, so uniqueness of identity proofs is not derivable.

**Theorem (Hofmann and Streicher, 1998).** Interpret a closed type as a groupoid, a dependent type over $A$ as a functor from $A$ into the category of groupoids, a term as a section of the corresponding fibration, and the identity type $\mathrm{Id}_A(a, b)$ as the discrete groupoid of morphisms from $a$ to $b$ in $A$. This interpretation validates all the rules of intensional Martin-Löf type theory, including the elimination rule for identity types with its computation rule on reflexivity. In this model the statement of uniqueness of identity proofs, namely $\Pi A : \mathcal{U}.\, \Pi a, b : A.\, \Pi p, q : \mathrm{Id}_A(a, b).\, \mathrm{Id}_{\mathrm{Id}_A(a,b)}(p, q)$, is false, because a groupoid with two distinct parallel isomorphisms interprets a type with two distinct identity proofs. Hence neither uniqueness of identity proofs nor the elimination rule known as axiom K is derivable in intensional type theory.

## Expansion

A formalization needs the category of groupoids with its structure for dependent sums and products, the interpretation of contexts as groupoids and of substitution as reindexing, and the verification of each typing and conversion rule. The identity type interpretation requires checking the elimination rule by transport along morphisms, with the computation rule holding strictly on identities.

The refutation is then the exhibition of a specific groupoid, for instance the one with a single object and a two-element automorphism group, in which the interpretation of the uniqueness statement is empty.

Key unstated prerequisites needed before this node is ready for formalization:

- A category-with-families (or comprehension category) structure on groupoids modelling contexts and substitution.
- Interpretation of identity types as hom-sets with transport, validating the elimination and computation rules.
- A specific groupoid whose parallel distinct isomorphisms refute the uniqueness statement.

## Depends on

- [Intuitionistic type theory](../../../Logic/type-theoretic-foundations/intuitionistic-type-theory.md)
- [Identity types and reflexivity](../../../Logic/type-theoretic-foundations/identity-types-and-reflexivity.md)

## Proof depends on

- [Intuitionistic type theory](../../../Logic/type-theoretic-foundations/intuitionistic-type-theory.md)
- [Identity types and reflexivity](../../../Logic/type-theoretic-foundations/identity-types-and-reflexivity.md)
- [The type theory λΠUN](martin-lof-type-theory-with-one-universe/the-type-theory-lambda-pi-u-n.md)

## Sources

- M. Hofmann and T. Streicher, The groupoid interpretation of type theory, in Twenty-Five Years of Constructive Type Theory, Oxford University Press (1998), 83–111, [https://doi.org/10.1093/oso/9780198501275.003.0008](https://doi.org/10.1093/oso/9780198501275.003.0008) (main theorems).
