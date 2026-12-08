# Correctness of the ALC tableau algorithm

Consider the rules of the [tableau algorithm for ALC](alc-tableau-algorithm.md), with the empty TBox and natural-number individual names. The negation-normal-form conversion turns every concept $C$ into a concept in negation normal form that holds at exactly the same elements as $C$ in every interpretation, with work at most $8$ times the number of nodes of $C$ in the syntax-tree cost model, unit-cost names included. For every finite set $S$ of ABoxes in negation normal form:

1. there is no infinite sequence of rule applications $S \to S_1 \to S_2 \to \cdots$, whatever the rule order and the fresh names;
2. some sequence of rule applications from $S$ reaches a set in which every ABox is complete;
3. every set $T$ reachable from $S$ by rule applications is in negation normal form and is consistent exactly when $S$ is, and, if every ABox of $T$ is complete, $T$ contains an open ABox exactly when $S$ is consistent.

For a concept $C_0$ in negation normal form and an individual name $x_0$, the set $\{\{C_0(x_0)\}\}$ is in negation normal form and is consistent exactly when $C_0$ is satisfiable with respect to the empty TBox. The ABox consistency test is the case $S = \{\mathcal A\}$ for an ABox $\mathcal A$ in negation normal form.

The source states termination and correctness only for the start sets $\{\{C_0(x_0)\}\}$ and $\{\mathcal A_0\}$, and linear time without a cost model; it does not prove the statement for other finite sets of ABoxes, nor the bound $8$ times the number of nodes.

## Expansion

Statement prerequisites:

- [Tableau algorithm for ALC](alc-tableau-algorithm.md)

## Sources

- F. Baader and U. Sattler, "An overview of tableau algorithms for description logics", *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, Section 3, Lemma 1 and the proof sketch after it, p. 8.
