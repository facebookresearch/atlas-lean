# Running time of Bayes-ball with marks

Let $(V,E,F)$ be a finite structured belief network with deterministic nodes $F$. For arbitrary
query and observed sets $X,Z \subseteq V$, possibly empty or overlapping, let $E_m$ consist of
the edges with at least one endpoint that receives a top or bottom mark during Bayes-ball.

Use local graph access: incoming and outgoing edges are listed separately at each node,
with membership in $X$, $Z$ and $F$ given by node flags. The search keeps a list of pending
visits. The work counted is node processing (including initialising flags and collecting
outputs) and incident edge traversals. Given these lists and flags, Bayes-ball with top and
bottom marks runs in time

$$
O(\lvert V\rvert + \lvert E_m\rvert),
$$

with worst-case bound $O(\lvert V\rvert + \lvert E\rvert)$.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Functional determination in a belief network](functional-determination.md)
- [Bayes-ball with top and bottom marks](bayes-ball-marking.md)
- [Directed adjacency graph](../../../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)
- [Incoming and outgoing lists for graph searches](incoming-and-outgoing-lists.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, §3.2, pp. 483–484 (visit list and marks), and §3.3, Theorem 4 and proof, pp. 484–485 (local graph operations and both bounds).
- P. Morin, [*Open Data Structures: An Introduction*](https://www.aupress.ca/app/uploads/120226_99Z_Morin_2013-Open_Data_Structures.pdf), Athabasca University Press, 2013, Chapter 12, p. 248, §12.2, pp. 252–255 and §12.3.1, pp. 256–257 (representation of node data by indexed arrays and of edges by adjacency lists).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §5, pp. 529–530 (incoming and outgoing lists for graph access, not the bound for Bayes-ball).
