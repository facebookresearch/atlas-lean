# A greedy double-cut-and-join run

Let $A$ and $B$ be genomes on the same $N$ genes. Write each genome as a partition of
its extremities into pairs (adjacencies) and singletons (telomeres). Start with $G=A$.
A greedy run makes two passes over the fixed target $B$, visiting each element of the
specified type once, in any order within its pass.

1. For a target adjacency $\{p,q\}$, let $u$ and $v$ be the elements of the current
   $G$ containing $p$ and $q$, respectively. If $u=v$, do nothing. Otherwise remove
   $u$ and $v$ and insert $\{p,q\}$. Also insert
   $(u\setminus\{p\})\cup(v\setminus\{q\})$ if it is nonempty. In particular, joining
   two telomeres inserts only the pair.
2. For a target telomere $\{p\}$, do nothing if $\{p\}$ is already in $G$.
   Otherwise replace the pair $\{p,r\}$ containing $p$ by $\{p\}$ and $\{r\}$.

The output sequence records each replacement once, by its removed and inserted
elements, in execution order. A visit that does nothing contributes no operation.
For $N=0$ both passes and the output sequence are empty.

## Depends on

- [Genomes on extremities](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-genome.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §5 (Algorithm 2, p. 170); for the two-telomere case of
  line 5, §2 (Definition 1(c), p. 164) and §3 (p. 166).
