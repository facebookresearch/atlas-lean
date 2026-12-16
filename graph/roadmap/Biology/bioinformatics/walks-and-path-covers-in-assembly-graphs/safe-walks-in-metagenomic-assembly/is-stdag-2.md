# s-t DAG

A digraph `G` with nodes `s` and `t` is an `s`-`t` DAG when it has no directed
cycle (`Digraph.IsAcyclic`), every node is reachable from `s` and every node reaches `t`;
reachability is the reflexive-transitive closure of adjacency.

## Sources

- F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for Path-Covering Problems*, ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871v4, Section 1, footnote 3.
