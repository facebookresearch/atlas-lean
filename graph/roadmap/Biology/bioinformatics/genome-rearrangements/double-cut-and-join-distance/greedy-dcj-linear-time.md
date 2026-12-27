# Linear-time optimal sorting by double cuts and joins

Let $A$ and $B$ be genomes on the same $N$ genes, given by their two-table
representations. Let $C$ and $I$ count the cycles and odd-length paths, respectively,
in the adjacency graph of $A$ and $B$.

The greedy algorithm can output a shortest sequence of double cuts and joins (DCJs)
transforming $A$ into $B$ in $O(N)$ time. Its length, the DCJ distance, is

$$
d_{\mathrm{DCJ}}(A,B) = N - (C + I/2) \le N.
$$

The time bound counts both passes over $B$, including visits that make no change,
and the output of the replacements, not a copy of the whole genome after each step.
An indexed cell read or write, a comparison of extremities or indices, an index
increment or decrement, and writing one extremity to the output each cost constant
time. For $N=0$ the sequence is empty.

## Depends on

- [Genome tables indexed by gene extremity](genome-tables.md)
- [A greedy double-cut-and-join run](greedy-dcj-run.md)
- [Double cut and join operations](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/is-dcj.md)
- [DCJ distance at most k](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/dcjwithin.md)
- [Num Cycles](num-cycles.md)
- [Num Odd Paths](num-odd-paths.md)

## Proof depends on

- [Optimality of greedy DCJ sorting](greedy-dcj-optimality.md)
- [Constant-time access and updates in greedy DCJ sorting](greedy-dcj-step-cost.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §4 (Definition 2 and Tables 1 and 2, pp. 168–169) and §5
  (Algorithm 2, p. 170, and Theorem 1 and its proof, p. 171).
