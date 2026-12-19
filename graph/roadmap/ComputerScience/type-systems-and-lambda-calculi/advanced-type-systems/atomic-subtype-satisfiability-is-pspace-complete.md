# Tiuryn: satisfiability of atomic subtype inequalities is PSPACE-complete

Deciding whether a finite system of subtype inequalities over simple types has a solution is exactly as hard as polynomial space: the problem is decidable but PSPACE-complete.

**Theorem (Tiuryn, 1992).** Fix a finite poset $P$ of atomic types and extend the ordering structurally to simple types over $P$ by the usual contravariant rule for arrows. Given a finite system of inequalities $\{\sigma_i \le \tau_i\}_{i \le n}$ between simple types with variables, deciding whether there is a substitution of ground types for the variables satisfying all the inequalities is PSPACE-complete. Hardness already holds for a fixed finite poset of atoms of small size, and membership in PSPACE holds for every finite atomic poset.

## Expansion

Membership in PSPACE is proved by reducing a system of inequalities to a reachability question in an exponentially large but implicitly described graph of subtyping constraints, which can be explored in polynomial space. Hardness is proved by encoding quantified Boolean formulas, with the contravariance of the arrow used to implement alternation.

A formalization needs the structural subtyping relation over a finite atomic poset, the notion of a solution of a system, the matching decision procedure, and the reduction from a PSPACE-complete problem.

Key unstated prerequisites needed before this node is ready for formalization:

- Structural subtyping over a finite poset of atoms, including the contravariant arrow rule.
- A polynomial-space decision procedure for solvability of inequality systems.
- A reduction from quantified Boolean formula validity encoding alternation by contravariance.

## Depends on

- [Simple type assignment à la Curry](../simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)

## Proof depends on

- [Subtyping in full F-sub is undecidable](subtyping-in-full-f-sub-is-undecidable.md)
- [Recursive types and their tree expansions](recursive-types-and-subtyping/recursive-types-and-their-tree-expansions.md)
- [Simple type assignment à la Curry](../simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)

## Sources

- J. Tiuryn, Subtype inequalities, Proceedings of the 7th IEEE Symposium on Logic in Computer Science (1992), 308–315, [https://doi.org/10.1109/lics.1992.185543](https://doi.org/10.1109/lics.1992.185543) (main theorem).
