# Strong bisimilarity of labelled Petri nets

Take the disjoint union of the two labelled reachability graphs. A *strong bisimulation* is a symmetric relation $R$ on its vertices satisfying the following condition for every pair $x\,R\,y$ and every letter $a$: for each edge $x\xrightarrow{a}x'$ there is an edge $y\xrightarrow{a}y'$ with $x'\,R\,y'$. The response is a single firing, even if several transitions have the same label.

Two markings are *strongly bisimilar* if some such relation contains their pair. Two nets are strongly bisimilar if their initial markings are.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Pairs of labelled ordinary Petri nets](labelled-net-pairs.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets: a survey*](https://arxiv.org/pdf/2411.01592v1), arXiv:2411.01592v1 (2024), §4, PDF pp. 11–12 (symmetric bisimulation and initial markings).
- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §2.1, Definition 4, p. 5, and p. 6 (comparison on the disjoint union).
