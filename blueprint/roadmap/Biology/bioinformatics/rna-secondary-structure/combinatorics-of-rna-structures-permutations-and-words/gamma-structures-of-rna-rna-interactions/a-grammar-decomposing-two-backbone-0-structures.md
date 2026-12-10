# A grammar decomposing two-backbone 0-structures

This page concerns $0$-structures over two backbones. These are RNA-RNA interaction structures whose irreducible blocks all have genus zero. The page asks whether a decomposition grammar describes this class exactly.

**Definitions.** A diagram over $b$ backbones is a set of arcs on $b$ horizontally placed, oriented backbones such that each vertex lies in at most one arc. For two RNA strands $R$ (first) and $S$, arcs may join two vertices of one strand, or one vertex of $R$ with one of $S$ (interaction arcs). Its genus is the genus of the oriented surface of its fatgraph. A **stack** is a maximal set of parallel arcs $(i,j),(i+1,j-1),\dots$. A **shadow** is a diagram with no non-crossing arcs and no isolated vertices in which every stack has size one. A diagram is **irreducible** if it is connected and any two arcs are linked by a chain of pairwise crossing arcs. For a diagram $X$, an irreducible $X$-shadow is an irreducible shadow all of whose arcs lie in $X$. $X$ is a **$0$-structure** if every irreducible $X$-shadow has genus $0$.

The grammar $\mathscr{G}_0$ is built from the following blocks:

- **Secondary structures** on one strand.
- **Gap structures.** A gap structure is a secondary structure over $[i,\ell]$ with a gap from $j$ to $h$, such that $(i,\ell)$ and $(j,h)$ are base pairs.
- **Hybrids.** A hybrid is a maximal unbranched stem-loop of interaction arcs.
- **Tight structures.** In a tight structure, the four ends $i, j$ on $R$ and $h, \ell$ on $S$ are endpoints of an irreducible shadow over two backbones.
- **Pre-tight structures.** A pre-tight structure contains a tight structure or a hybrid ending at $j$ and $\ell$.

Its productions work as follows:

1. They peel secondary-structure blocks from the inner ends of an arbitrary structure until a pre-tight structure is met.
2. They split a pre-tight structure into a hybrid or tight structure and an arbitrary structure.
3. They dissect a tight structure, in one way for each genus-$0$ irreducible two-backbone shadow, into maximal gap structures, hybrids and secondary structures.
4. They decompose hybrids arc by arc, and gap structures by the secondary-structure grammar.

**Lemma.** There is a grammar $\mathscr{G}_0$ such that every $0$-structure over two backbones decomposes uniquely via $\mathscr{G}_0$ and every diagram it generates is a $0$-structure over two backbones.

## Expansion

There are only seven genus-$0$ two-backbone shadows. The grammar inflates each of them into stacks, gaps and secondary structures.

## Sources

- Jørgen E. Andersen, Fenix W.D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA Interaction Structures", Journal of Computational Biology 19 (2012), 928–943, <https://doi.org/10.1089/cmb.2011.0308>. Published version of arXiv:1112.6194, cited next; locators there refer to the arXiv version.
- Jørgen E. Andersen, Fenix W. D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA interaction structures", arXiv (2011). Lemma 2. <https://doi.org/10.48550/arXiv.1112.6194>
