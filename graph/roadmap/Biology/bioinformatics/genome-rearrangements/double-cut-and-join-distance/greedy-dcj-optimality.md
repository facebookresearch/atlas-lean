# Optimality of greedy DCJ sorting

Let $A$ and $B$ be genomes on the same $N$ genes. Let $C$ count cycles and $I$ count
paths with an odd number of edges in their initial adjacency graph. For every greedy
run from $A$ to $B$, the number $k$ of recorded replacements satisfies

$$
k = N - (C + I/2).
$$

The output is a shortest sequence of double cuts and joins from $A$ to $B$: it
transforms $A$ into $B$, and if any sequence of at most $m$ such operations does so,
then $k\le m$.

## Depends on

- [A greedy double-cut-and-join run](greedy-dcj-run.md)
- [Double cut and join operations](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-dcj.md)
- [DCJ distance at most k](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/dcjwithin.md)
- [Num Cycles](num-cycles.md)
- [Num Odd Paths](num-odd-paths.md)

## Proof depends on

- [Greedy DCJ sorting reaches the target](greedy-dcj-sorts.md)
- [Progress of a greedy DCJ replacement](greedy-dcj-progress.md)
- [The DCJ distance formula](dcj-distance.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §3 (sorting and distance, p. 167) and §5 (Algorithm 2,
  Lemma 4 and Theorem 1, pp. 170–171).
