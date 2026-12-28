# Genome tables indexed by gene extremity

Let $G$ be a genome on $N$ genes. Each gene has two labelled extremities, a head and a
tail. The elements of $G$ partition the $2N$ extremities into adjacencies (unordered
pairs) and telomeres (singletons).

A two-table representation of $G$ consists of:

- A table with two rows and at most $2N$ columns, one column per element of $G$.
  An adjacency occupies both cells of its column, in either order. A telomere occupies
  just the first cell, with the second marked empty.
- An index with one column per gene and rows for head and tail. The gene label
  indexes its column directly. Each entry gives the column of the first table
  containing the corresponding extremity.

For $N=0$ both tables have zero columns.

## Depends on

- [Genomes on extremities](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-genome.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §3 (pp. 165–166) and §4 (pp. 168–169, Tables 1 and 2).
