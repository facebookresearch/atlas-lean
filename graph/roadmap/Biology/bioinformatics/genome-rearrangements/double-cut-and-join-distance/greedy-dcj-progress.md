# Progress of a greedy DCJ replacement

Fix genomes $A$ and $B$ on the same $N$ genes. For the current genome $G$ in a greedy
run from $A$ to $B$, let $C$ and $I$ count the cycles and odd paths in the adjacency
graph of $G$ and $B$. Its two vertex classes are the elements of the two genomes,
with one edge per extremity joining the two elements that contain it. Path length
counts edges.

Each recorded replacement increases $C+I/2$ by one. More precisely:

- In the adjacency pass it creates a cycle of length two. The new counts are
  $(C+1,I)$.
- In the telomere pass it creates two paths of length one. The new counts are
  $(C,I+2)$.

## Remarks

The source's claims beyond the statement above.

Bergeron, Mixtacki and Stoye bound the increase of $C+I/2$ by one for **any**
single DCJ on $G$ with target $B$ fixed (§2, Lemma 1, p. 165; §5, Lemma 3 and
the proof of Lemma 4, pp. 169–170).

## Depends on

- [A greedy double-cut-and-join run](greedy-dcj-run.md)
- [Is Cycle Component](is-cycle-component.md)
- [Is Odd Path Component](is-odd-path-component.md)
- [Num Cycles](num-cycles.md)
- [Num Odd Paths](num-odd-paths.md)

## Proof depends on

- [Greedy DCJ sorting reaches the target](greedy-dcj-sorts.md)

## Sources

- A. Bergeron, J. Mixtacki and J. Stoye, [A Unifying View of Genome Rearrangements](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2018winter/cg/bergeron_dcj.pdf),
  WABI 2006, LNBI 4175, §2 (p. 164), §4 (Definition 2, p. 168) and §5 (the two
  transformations after Lemma 4 and the proof of Theorem 1, pp. 170–171).
