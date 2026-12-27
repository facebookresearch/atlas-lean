# Greedy DCJ sorting reaches the target

Let $A$ and $B$ be genomes on the same $N$ genes. In every greedy run from $A$ with
target $B$, each recorded replacement is one double cut and join (DCJ) and leaves a
genome on the same extremities. After the adjacency pass the current genome contains
every adjacency of $B$. After the telomere pass it equals $B$.

## Depends on

- [A greedy double-cut-and-join run](greedy-dcj-run.md)
- [Genomes on extremities](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-genome.md)
- [Double cut and join operations](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-dcj.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §2 (Definition 1, p. 164) and §5 (Algorithm 2, the two
  transformations following Lemma 4, and Theorem 1, pp. 170–171).
