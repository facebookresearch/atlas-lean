# Functional determination in a belief network

A structured belief network consists of a finite directed acyclic graph $G=(V,E)$ and a set
$F \subseteq V$ of nodes designated as deterministic functions of their parents. The parents of
$v$ are the nodes $u$ with $u \to v$ in $E$.

For an observed set $Z \subseteq V$, the set $D_Z$ of nodes determined by $Z$ is defined
recursively: $v \in D_Z$ if and only if $v \in Z$ or both $v \in F$ and every parent of $v$
belongs to $D_Z$. This includes deterministic nodes without parents, even for $Z=\varnothing$.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Parents of a vertex in a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/parents-of.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, §§2.1 and 2.2, pp. 480–481 (network and recursion).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §4, first definition, p. 516 (including the parentless case).
