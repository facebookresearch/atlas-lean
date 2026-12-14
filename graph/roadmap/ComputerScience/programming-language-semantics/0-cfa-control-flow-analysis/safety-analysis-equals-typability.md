# Palsberg–O'Keefe: safety analysis equals typability

Flow-based safety analysis and typing with recursive types and subtyping accept exactly the same programs, so each gives an algorithm for the other.

**Theorem (Palsberg and O'Keefe, 1995).** Let the safety analysis be the constraint-based flow analysis that computes, for each subterm, a set of abstract closures and rejects a program when an application may apply a non-function. Let the type system be Curry-style typing with recursive types and the Amadio–Cardelli subtyping relation (equivalently, typing over the type lattice of regular trees with the usual subtyping on them). Then for every untyped lambda term $M$ with constants, $M$ passes the safety analysis if and only if $M$ is typable in that type system. Both directions are constructive: a flow solution yields a typing and a typing yields a flow solution, and the translations are computable in polynomial time.

## Expansion

A formalization needs the constraint system of the analysis, its least solution, the recursive-type system with subtyping, and the two translations. From a flow solution one defines a type for every subterm as the recursive type describing the set of closures that may flow there; from a typing one reads off a flow solution by interpreting each type as its set of closures.

The soundness of each translation is proved by induction on the term structure, with the subtyping rule matching the inclusion of flow sets.

Key unstated prerequisites needed before this node is ready for formalization:

- The constraint system of the flow analysis and the existence of its least solution.
- Recursive types as regular trees with the Amadio–Cardelli subtyping relation.
- The two translations between flow solutions and typings, with their soundness proofs.

## Depends on

- [The cubic algorithm computes the least solution of closure analysis](solve-constraints.md)
- [Recursive types and their tree expansions](../../type-systems-and-lambda-calculi/advanced-type-systems/recursive-types-and-subtyping/recursive-types-and-their-tree-expansions.md)

## Proof depends on

- [The cubic algorithm computes the least solution of closure analysis](solve-constraints.md)
- [The least solution lies below every solution](least-solution-le.md)
- [Recursive types and their tree expansions](../../type-systems-and-lambda-calculi/advanced-type-systems/recursive-types-and-subtyping/recursive-types-and-their-tree-expansions.md)

## Sources

- J. Palsberg and P. O'Keefe, "A type system equivalent to flow analysis", ACM Transactions on Programming Languages and Systems 17(4), 1995, 576–599, [https://doi.org/10.1145/210184.210187](https://doi.org/10.1145/210184.210187) (main theorem — equivalence of safety analysis and typability).
