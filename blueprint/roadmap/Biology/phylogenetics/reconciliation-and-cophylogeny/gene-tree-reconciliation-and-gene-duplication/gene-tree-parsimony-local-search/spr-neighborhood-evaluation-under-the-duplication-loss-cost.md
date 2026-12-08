# SPR neighborhood evaluation under the duplication–loss cost

**Setting.** Let $S$ be a rooted binary species tree on $n$ leaves and $\mathcal G$ a collection of $k$ rooted binary gene trees whose leaves are labeled by species of $S$. For $G \in \mathcal G$, the LCA mapping $\mathcal M_{G,S}(g) = \mathrm{lca}_S(\text{species below } g)$ defines the duplications $\mathrm{Dup}(G,S) = \{g : \mathcal M(g) \in \mathcal M(\mathrm{Ch}(g))\}$ and the losses $\mathrm{Loss}(G, S) = \sum_g \mathrm{Loss}(G,S,g)$, where $\mathrm{Loss}(G,S,g) = 0$ if $g$ and both children map to the same node and otherwise $\sum_{g' \in \mathrm{Ch}(g)} |d(\mathcal M(g), \mathcal M(g')) - 1|$ with $d$ the edge distance in $S$ restricted to the species of $G$. The duplication–loss cost is $\Delta(\mathcal G, S) = \sum_{G} (|\mathrm{Dup}(G,S)| + \mathrm{Loss}(G,S))$, and gene tree parsimony seeks $S$ minimizing it. Let $m = |\mathrm{Le}(S)| + |\mathrm{Le}(G)|$ (gene trees of similar size). For a non-root node $v$ of $S$, $\mathrm{SPR}_S(v)$ is the set of trees obtained by pruning the subtree rooted at $v$ and regrafting it on any other edge of the planted tree; $\mathrm{SPR}_S$ is the union over $v$.

**Theorem.**

1. (SPR-RS) The duplication–loss costs $\Delta(\mathcal G, T)$ of all $T \in \mathrm{SPR}_S(v)$ for a fixed pruned node $v$, and hence a minimizer, can be computed in $O(km)$ time.
2. (SPR-S) A tree of minimum cost in the whole SPR neighborhood $\mathrm{SPR}_S$ can be found in $O(kmn)$ time, a factor $n$ faster than recomputing each of the $\Theta(n^2)$ neighbors from scratch.
3. (TBR-S) A tree of minimum cost in the rooted TBR neighborhood can be found in $O(kmn^2)$ time.

The same bounds hold for the deep coalescence cost; for a uniquely labeled $G$ with $\mathrm{Le}(G) = \mathrm{Le}(S)$ it equals $\mathrm{Loss}(G,S) - 2|\mathrm{Dup}(G,S)|$.

## Depends on

- [Is LCAReconciliation](../../../../not-yet-classified/lcareconciliation/is-lcareconciliation.md)

## Expansion

Fix the pruned node $v$, work in the tree $N$ obtained by regrafting $v$ above the root of $S$, with $u$ the sibling of $v$ in $N$, and colour a gene-tree node red, blue or green according as its LCA image in $N$ lies in $N_v$, is the root of $N$, or lies in $N_u$. Red and green nodes keep their LCA images under every regraft (Lemma 1), while a blue node $g$ is mapped to $\mathrm{lca}(v, \mathcal M_{\Gamma,N}(g))$, where $\Gamma$ is $G$ with its red nodes removed (Lemma 2). Red nodes keep their losses (Lemma 3). A green node $g$ with image $a$ and children's images $b, c$ gains exactly one loss when the regraft point $x$ satisfies $b \le_N x <_N a$ or $c \le_N x <_N a$, that is, lies on the path from its image to a child's image, and keeps its losses otherwise (Lemma 4). For blue nodes the change follows the case analysis of Lemmas 5–8, with unit steps, steps of $2$ and linear growth along a path as the regraft point moves down $N_u$. Six counters at the nodes of $N_u$ record these contributions, and a constant number of traversals of $N_u$ turns them into all regraft loss counts for one gene tree in $O(m)$ time (Lemma 9). A TBR move is an SPR move with a rerooted pruned subtree, which reduces TBR-S to $O(n^2)$ SPR-RS instances.

## Sources

- M. S. Bansal, J. G. Burleigh and O. Eulenstein, "Efficient genome-scale phylogenetic analysis under the duplication-loss and deep coalescence cost models", *BMC Bioinformatics* 11 (Suppl. 1) (2010) S42, Definitions 1–7, Problem 1, Lemmas 1–9, Theorems 1–2 and the section on the deep coalescence cost model. <https://doi.org/10.1186/1471-2105-11-s1-s42> (PMC3009515)
