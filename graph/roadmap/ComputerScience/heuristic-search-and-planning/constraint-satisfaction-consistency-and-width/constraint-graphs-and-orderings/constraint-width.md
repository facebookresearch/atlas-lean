# Ordinary width of a constraint graph

Let a binary constraint satisfaction problem have finitely many variables with decidable equality.
For each ordering of the variables, count the earlier neighbours of each variable in the original
simple constraint graph. The width of the ordering is the largest of these counts, or $0$ if there
are no variables. The ordinary width of the graph is the minimum of these widths over all orderings.

## Related topics

- [Binary constraint satisfaction problem](../../ac-3-algorithm/binary-csp.md)
- [Simple constraint graph](simple-constraint-graph.md)
- [Width of a vertex in an ordering](vertex-width.md)
- [Width of an ordering](order-width.md)
- [Width zero](../constraint-width-eq-zero-iff.md)
- [Forests have ordinary width at most one](../constraint-width-le-one-of-is-acyclic.md)
- [Induced width of an ordering](../../../machine-learning/probabilistic-graphical-models/induced-width-of-an-ordering.md) describes the separate construction with fill edges and the relation of its minimum to treewidth.

## Sources

- V. Kumar, *Algorithms for Constraint-Satisfaction Problems: A Survey*, AI Magazine 13(1) (1992), p. 36 (vertex, ordering and graph widths). Counting neighbours in the simple graph and taking the empty maximum to be zero are conventions here. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
