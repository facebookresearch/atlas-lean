# Arenas-Libkin: XML data exchange

In XML data exchange, where documents conforming to a source DTD are restructured under a target DTD through tree-pattern dependencies, deciding consistency of a setting is EXPTIME-complete, and certain answers are polynomial for nested-relational target DTDs.

**Theorem (Arenas and Libkin, 2008).** An *XML data exchange setting* consists of a source DTD $D_S$, a target DTD $D_T$ and a finite set $\Sigma$ of source-to-target dependencies $\psi_S(\bar x, \bar y) \to \psi_T(\bar x, \bar z)$ between tree patterns over the element types and attributes of the two DTDs. Trees are finite ordered unranked trees with data values in attributes; a target tree $T$ conforming to $D_T$ is a *solution* for a source tree $S$ conforming to $D_S$ if every match of a left-hand side in $S$ extends to a match of the corresponding right-hand side in $T$. The setting is *consistent* if some source tree conforming to $D_S$ has a solution. The certain answers of a query $Q$ for $S$ are the tuples in $Q(T)$ for every solution $T$ of $S$.

1. Deciding, given a setting, whether it is consistent is $\mathsf{EXPTIME}$-complete.
2. For every fixed setting in which every dependency is *fully specified* (the target patterns use only the child axis and explicit element types, without wildcards or descendant) and the target DTD is *nested-relational* (non-recursive, and each production has the form $\ell \to \hat\ell_1 \cdots \hat\ell_m$ with distinct element types and each $\hat\ell_i$ one of $\ell_i, \ell_i?, \ell_i^*, \ell_i^+$), a canonical solution of $S$ can be computed in time polynomial in $\lvert S \rvert$, and the certain answers of every fixed union of conjunctive tree queries are the null-free answers on it.
3. There are fixed settings, with fully specified dependencies and target productions outside the tractable class, for which deciding certain answers of a fixed conjunctive tree query is $\mathsf{coNP}$-complete. The paper's dichotomy theorem (Theorem 6.2) classifies, for every admissible class of regular expressions used in productions, the corresponding classes of settings into those with polynomial-time and those with $\mathsf{coNP}$-complete query answering.

## Expansion

Consistency reduces to nonemptiness of tree automata built from the two DTDs and the dependencies, the exponential coming from the interaction of patterns with the regular expressions in productions; hardness encodes alternating polynomial-space computations. For item 2, a tree chase starting from the minimal target tree conforming to the nested-relational DTD inserts, for each match of a left-hand side, the required right-hand-side pattern with nulls, merging nodes whose position in the target DTD forces them to be unique; the result is a solution that maps homomorphically into every solution, and conjunctive tree queries are preserved under such homomorphisms. For item 3, a production that is not of the tractable form leaves several incomparable ways of completing a solution, which encode a $\mathsf{coNP}$-complete problem such as non-3-colourability in the certain answers; the dichotomy theorem makes this precise uniformly over admissible classes of regular expressions.

Key unstated prerequisites needed before this node is ready for formalization:

- DTDs, tree patterns, fully specified dependencies and XML data exchange settings with their solutions.
- Nested-relational DTDs and the tree chase producing canonical solutions.
- Tree automata nonemptiness and the encoding used for the $\mathsf{EXPTIME}$ lower bound.

## Depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The class coNP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The core of the universal solutions in data exchange](core-of-the-universal-solutions.md)
- [Bottom-up finite tree automata](../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The class coNP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Sources

- M. Arenas and L. Libkin, "XML data exchange: consistency and query answering", Journal of the ACM 55(2) (2008), Article 7, [doi:10.1145/1346330.1346332](https://doi.org/10.1145/1346330.1346332) (Theorem 4.1 for consistency; the polynomial-time canonical solution for nested-relational DTDs; Theorem 6.2 for the dichotomy).
