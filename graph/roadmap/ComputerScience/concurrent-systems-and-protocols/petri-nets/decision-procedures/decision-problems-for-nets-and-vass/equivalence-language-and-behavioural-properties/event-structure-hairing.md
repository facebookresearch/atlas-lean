# Hairing of an event structure

Let $\mathcal E=(E,\le,\#)$ be an event structure. Its hairing $\widehat{\mathcal E}$ keeps all original events and their order and conflict relations, and adjoins a distinct fresh event $h_c$ for each $c\in D(\mathcal E)$. The only new strict order pairs are $e<h_c$ with $e\in c$. For $e\in E$, the events $e$ and $h_c$ are in conflict exactly when $e\notin c$. Any two distinct new events are in conflict.

## Depends on

- [Event structure](event-structure.md)
- [Configuration domain of an event structure](event-structure-domain.md)

## Proof depends on

None.

## Sources

- Jérémie Chalopin and Victor Chepoi, "1-Safe Petri Nets and Special Cube Complexes: Equivalence and Applications", ACM Transactions on Computational Logic 20(3) (2019), doi:10.1145/3322095, arXiv:1810.03395v2, Sections 2.3 and 9.1, pp. 5 and 27.
