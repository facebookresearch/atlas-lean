# Hypergraph

The hypergraph `H_q` of a conjunctive query `Q`: its vertices are exactly the variables in the
head or body, and its hyperedges are the sets of variables occurring in body atoms. Constants
contribute no vertices, repeated variables count once, and equal variable sets from different atoms
collapse to one hyperedge. Its vertex and per-atom edge sets agree with `Query.hypergraphVertices`
and `Query.hypergraphEdges` from `WantedExt.ComputerScience.QueryHypergraphWanted`.

## Sources

- Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022), the definition preceding Definition 18.4, p. 154.
