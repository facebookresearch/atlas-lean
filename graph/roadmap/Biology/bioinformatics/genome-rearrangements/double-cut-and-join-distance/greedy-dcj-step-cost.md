# Constant-time access and updates in greedy DCJ sorting

Let $A$ and $B$ be genomes on the same $N$ genes, stored in two-table form. Count
an indexed cell read or write, a comparison of extremities or indices, and an index
increment or decrement as constant-time operations.

At any stage of the greedy run from $A$ to $B$, the element of the current genome
containing a specified extremity can be found in $O(1)$ time. Given the next target
adjacency or telomere, one can decide whether to make a replacement and, if needed,
perform it and update the tables of the current genome in $O(1)$ time. The bound is
uniform in $N$ and in the choice of the two genomes.

## Depends on

- [Genome tables indexed by gene extremity](genome-tables.md)
- [A greedy double-cut-and-join run](greedy-dcj-run.md)

## Proof depends on

- [Greedy DCJ sorting reaches the target](greedy-dcj-sorts.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §4 (table access, pp. 168–169, Tables 1 and 2) and §5
  (Algorithm 2, p. 170, and the proof of Theorem 1, p. 171).
