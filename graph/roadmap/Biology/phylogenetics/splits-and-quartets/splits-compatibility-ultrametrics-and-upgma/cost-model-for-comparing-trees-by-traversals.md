# Cost model for comparing trees by traversals

The input consists of the integer $n$ and two trees whose leaves are labelled by the integers $1,\ldots,n$, the same integer standing for the same label in both trees. A rooted tree is given by its root and, for each vertex, either the list of its children, when the vertex is internal, or its label, when it is a leaf. An unrooted tree is given by the list of its vertices, the list of neighbors of each vertex and the label of each leaf.

An algorithm in this model runs on a machine that performs the following operations, each at a cost of one unit:

- test whether a vertex is a leaf, read the label of a leaf, test whether two vertices are equal, and move to the first entry of a list (the list of vertices, or the list of children or neighbors of a vertex) or from an entry to the next one;
- call a procedure on a vertex, with a fixed number of arguments that are vertices or integers, and return from it with a fixed number of integers, the machine keeping the call stack;
- read or write one field of one row of a table, the row being given by an integer in $[n]$;
- add, subtract or compare two integers of absolute value at most $2n$, and copy such an integer or a truth value between a fixed number of local variables.

A table has $n$ rows, indexed by $[n]$, each with a fixed number of fields holding an integer of absolute value at most $2n$ or a truth value; creating one, with every field $0$ or false, costs $n$ units. The cost of a run is the number of units its operations take. Arithmetic is counted per operation on integers of $O(\log n)$ bits, not per bit.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)
- [Tree (undirected simple graph)](../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Appendix, Algorithm Implementation, pp. 1401–1402, where each traversal of a tree performs a constant number of operations at each vertex and the table $X$ has $n$ rows (Algorithms 2 and 3, p. 1402). The source names no machine model; this page fixes one.

## Related topics

- [Work and storage for an alignment table](../../../bioinformatics/sequence-alignment/alignment-table-cost-model.md) — a unit-cost model for table algorithms
