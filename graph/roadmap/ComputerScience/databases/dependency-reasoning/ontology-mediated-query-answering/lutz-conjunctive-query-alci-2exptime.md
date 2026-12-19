# Lutz: conjunctive query entailment in ALCI is 2EXPTIME-complete

Adding inverse roles makes conjunctive query entailment over description logic knowledge bases harder than satisfiability: for ALCI with general TBoxes it is 2EXPTIME-complete, whereas for SHQ, without inverse roles, it stays EXPTIME-complete.

**Theorem (Lutz, 2008).** Consider the problem of deciding, given a knowledge base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ consisting of a general TBox $\mathcal{T}$ and an ABox $\mathcal{A}$, and a Boolean conjunctive query $q$ (whose atoms use concept names and role names of $\mathcal K$), whether $q$ is true in every model of $\mathcal{K}$; complexity is combined complexity in $\lvert \mathcal K \rvert + \lvert q \rvert$.

1. For $\mathcal{ALCI}$ knowledge bases the problem is $2\mathsf{EXPTIME}$-complete; the lower bound holds already for knowledge bases with an empty ABox and a fixed query signature, and the TBox is part of the input.
2. For $\mathcal{SHQ}$ knowledge bases (transitive roles, role hierarchies and qualified number restrictions with numbers coded in binary, no inverse roles) the problem is $\mathsf{EXPTIME}$-complete, with the paper's convention on which role names (transitive or not) may occur in query atoms.

## Expansion

The lower bound in item 1 is proved by a reduction given in the paper: the TBox, using inverse roles, generates tree-shaped models encoding exponentially large configurations of a computation, and a conjunctive query of polynomial size, whose ability to navigate both up and down the tree depends on the inverse roles, detects defects between related configurations. The upper bound reduces query entailment to satisfiability: the query is split into its tree-shaped parts, and a TBox of exponential size spoils every possible tree-shaped match, so that $\mathcal K$ entails $q$ iff the extended knowledge base is unsatisfiable, decided in exponential time in its size. For $\mathcal{SHQ}$ the absence of inverse roles bounds the number of relevant query splittings so that the spoiling TBox stays polynomial, and the $\mathsf{EXPTIME}$ satisfiability procedure for $\mathcal{SHQ}$ with binary numbers applies.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree-shaped models of $\mathcal{ALCI}$ and $\mathcal{SHQ}$ knowledge bases.
- Splittings of a conjunctive query into tree-shaped and ABox-mapped parts, and the spoiler concepts that rule out their matches.
- Alternating exponential-space Turing machines and $\mathsf{AEXPSPACE} = 2\mathsf{EXPTIME}$.

## Depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- C. Lutz, "The complexity of conjunctive query answering in expressive description logics", Automated Reasoning, 4th International Joint Conference (IJCAR 2008), Lecture Notes in Computer Science 5195, Springer, 2008, pp. 179–193, [doi:10.1007/978-3-540-71070-7_16](https://doi.org/10.1007/978-3-540-71070-7_16) (2EXPTIME-completeness for ALCI and EXPTIME-completeness for SHQ).
