# Genus additivity of two-strand gamma-structures

This page concerns $\gamma$-structures over two backbones, which are RNA-RNA interaction structures built from irreducible blocks of bounded genus. It asks how the genus of such a structure follows from the genera of its irreducible blocks.

**Definitions.** A diagram over $b$ backbones is a set of arcs on $b$ horizontally placed, oriented backbones such that each vertex lies in at most one arc (each nucleotide forms at most one base pair). For two RNA strands $R$ (first) and $S$, arcs may join two vertices of one strand, or one vertex of $R$ with one of $S$ (interaction arcs). Its genus $g$ is the genus of the oriented surface of its fatgraph. A **stack** is a maximal set of parallel arcs $(i,j),(i+1,j-1),\dots$. A **shadow** is a diagram with no non-crossing arcs and no isolated vertices in which every stack has size one. A diagram is **irreducible** if it is connected and any two arcs are linked by a chain of pairwise crossing arcs. For a diagram $X$, an irreducible $X$-shadow is an irreducible shadow all of whose arcs lie in $X$. $X$ is a **$\gamma$-structure** if every irreducible $X$-shadow has genus at most $\gamma$. The gluing map $\alpha$ sends a diagram $E$ over two backbones to the diagram over one backbone obtained by joining the $3'$ end of $R$ to the $5'$ end of $S$. Split the irreducible $E$-shadows into $\mathbb{I}_1(E)$ (those over one backbone) and $\mathbb{I}_2^i(E)$ (those over two backbones with $g(\alpha(S')) = g(S') + i$, $i \in \{0,1\}$).

**Lemma.** If $E$ is a $\gamma$-structure over two backbones with $\mathbb{I}_2^0(E) \cup \mathbb{I}_2^1(E) \ne \emptyset$ (some irreducible $E$-shadow lies over both backbones), then
$$g(E) = \begin{cases} \displaystyle\sum_{S' \in \mathbb{I}_1(E)} g(S') + \sum_{S' \in \mathbb{I}_2^0(E)} g(S') + \sum_{S' \in \mathbb{I}_2^1(E)} \big(g(S') + 1\big), & \mathbb{I}_2^0(E) \ne \emptyset,\\[2ex] \displaystyle\sum_{S' \in \mathbb{I}_1(E)} g(S') + \sum_{S' \in \mathbb{I}_2^1(E)} \big(g(S') + 1\big) - 1, & \mathbb{I}_2^0(E) = \emptyset. \end{cases}$$

## Expansion

The genus of $\alpha(E)$ is additive over its irreducible components. The gluing raises the genus by one exactly when no two-backbone component absorbs it, and subtracting its contribution gives the two-case formula.

The hypothesis that some irreducible $E$-shadow lies over both backbones is needed for the fatgraph genus. Without it the second case fails: two one-vertex backbones joined by a single interaction arc form a $0$-structure with $\mathbb{I}_1(E) = \mathbb{I}_2^0(E) = \mathbb{I}_2^1(E) = \emptyset$. Its fatgraph is a tree, so $g(E) = 0$, but the formula gives $-1$. The formula holds without the hypothesis under another convention. In that convention $g(X) = g(\sigma(X))$, where $\sigma(X)$ is the shadow of $X$. A diagram whose backbones carry no crossing arcs then has as shadow $b$ empty backbones, and each empty backbone contributes one boundary component. The genus of this disconnected shadow is read off from $2 - 2g = v - e + r$.

## Sources

- Jørgen E. Andersen, Fenix W.D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA Interaction Structures", Journal of Computational Biology 19 (2012), 928–943, <https://doi.org/10.1089/cmb.2011.0308>. Published version of arXiv:1112.6194, cited next; locators there refer to the arXiv version.
- Jørgen E. Andersen, Fenix W. D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA interaction structures", arXiv (2011). Lemma 1. <https://doi.org/10.48550/arXiv.1112.6194>
