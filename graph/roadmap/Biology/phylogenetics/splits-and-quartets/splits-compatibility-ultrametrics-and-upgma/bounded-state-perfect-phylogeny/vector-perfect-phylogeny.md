# Perfect phylogeny on state vectors

Let $S$ be the distinct rows of a species matrix with $m$ characters and state alphabets $A_1,\ldots,A_m$. A **perfect phylogeny on state vectors** for $S$ is a tree $T$ satisfying all three conditions:

1. Its vertices are vectors, with $S\subseteq V(T)\subseteq A_1\times\cdots\times A_m$.
2. Every leaf belongs to $S$. An observed vector need not be a leaf.
3. For each character $c$ and each state $j\in A_c$, the vertices $v$ with $v_c=j$ induce a connected subtree of $T$.

For a single observed vector the tree consisting of that vertex is allowed. For a nonempty subset of rows, use the state sets observed in those rows, keeping their original names when referring to the full matrix.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.2, p. 61, state convention and conditions (C1)–(C3); §4.4, p. 67, proof of Lemma 10 (states in the restricted trees); §4.6, p. 73, singleton case of PHYLOGENY.
