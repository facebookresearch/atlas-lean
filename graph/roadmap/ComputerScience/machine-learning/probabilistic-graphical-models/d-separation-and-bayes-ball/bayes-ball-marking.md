# Bayes-ball with top and bottom marks

Let $(V,E,F)$ be a structured belief network with deterministic nodes $F$. Let $X,Z \subseteq V$
be the query and observed sets. Either may be empty and they may overlap.

Initially no node is visited or marked. Schedule a visit from a child at each $x \in X$, even
if $x$ has no children. While visits remain, choose a scheduled node $v$, remove its pending
visits and record it as visited. Apply the following rules for each pending direction:

- From a child: if $v \in Z$, do nothing. Otherwise request a top mark and, if $v \notin F$, also a bottom mark.
- From a parent: request a top mark if $v \in Z$ and a bottom mark otherwise.

Only a new mark takes effect. On first marking the top of $v$, schedule each parent of $v$
for a visit from a child. On first marking its bottom, schedule each child of $v$ for a visit
from a parent. Here $u \to v$ makes $u$ a parent of $v$ and $v$ a child of $u$.

When the schedule is empty, the irrelevance output $I$ consists of all nodes without a bottom
mark. The other two outputs are the nodes with a top mark and the visited nodes in $Z$.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Parents of a vertex in a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/parents-of.md)
- [Ball Dir](../../markov-properties-and-structure-learning/bayes-ball/ball-dir.md)
- [Functional determination in a belief network](functional-determination.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, §3.1, Figure 2, p. 482 (routing), and §3.2, Algorithm 2, pp. 483–484 (marks, schedule and outputs).
