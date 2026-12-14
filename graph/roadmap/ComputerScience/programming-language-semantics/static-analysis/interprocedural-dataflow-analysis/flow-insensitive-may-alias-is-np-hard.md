# Horwitz: precise flow-insensitive may-alias analysis is NP-hard

Even forgetting the order of statements does not make exact pointer analysis tractable: the precise flow-insensitive may-alias problem is NP-hard.

**Theorem (Horwitz, 1997).** Consider programs with pointers but without procedure calls, and define the precise flow-insensitive may-alias relation as the set of pairs of expressions that are aliased in some execution of some permutation-closed (order-insensitive) abstraction of the program, that is, the smallest relation consistent with executing the statements in any order any number of times. Deciding whether a given pair of expressions belongs to this relation is NP-hard, by reduction from the satisfiability of Boolean formulas in conjunctive normal form. Hence practical flow-insensitive analyses, such as inclusion-based or unification-based pointer analysis, necessarily compute approximations of this relation.

## Expansion

A formalization needs the flow-insensitive execution model, the definition of precise may-alias in that model, and the reduction from satisfiability: Boolean variables are encoded by pointers that may be set to one of two locations, clauses by pointer chains whose completion requires a satisfying assignment, and the target aliasing question holds exactly when the formula is satisfiable.

The proof must also check that the encoding is polynomial-time computable and that the flow-insensitive abstraction does not accidentally create the target alias.

Key unstated prerequisites needed before this node is ready for formalization:

- The flow-insensitive execution model and the precise may-alias relation it induces.
- A polynomial-time encoding of conjunctive normal form satisfiability by pointer assignments.
- The correctness argument showing the target alias arises exactly for satisfiable formulas.

## Depends on

- [Andersen's inclusion constraints](../inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)
- [Steensgaard's analysis in almost linear time](../inclusion-and-unification-based-pointer-analysis/steensgaard-s-analysis-in-almost-linear-time.md)

## Proof depends on

- [Andersen's inclusion constraints](../inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)
- [Steensgaard's analysis in almost linear time](../inclusion-and-unification-based-pointer-analysis/steensgaard-s-analysis-in-almost-linear-time.md)
- [Context-free-language reachability](context-free-language-reachability.md)

## Sources

- S. Horwitz, "Precise flow-insensitive may-alias analysis is NP-hard", ACM Transactions on Programming Languages and Systems 19(1), 1997, 1–6, [https://doi.org/10.1145/239912.239913](https://doi.org/10.1145/239912.239913) (main theorem — reduction from 3SAT).
