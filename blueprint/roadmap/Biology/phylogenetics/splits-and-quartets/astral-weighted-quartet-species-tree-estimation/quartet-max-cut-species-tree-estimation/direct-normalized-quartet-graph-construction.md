# Direct normalized quartet graph construction

This page concerns how the normalized quartet graph of one TREE-QMC subproblem can be obtained from $k$ gene trees. The question is whether its good and bad edge weights need the weights of all quartets as input, or can be computed from the gene trees themselves, and at what cost.

**Quartet graph.** Let $\mathcal T$ be a set of $k$ unrooted gene trees on $n$ species. A quartet $A,B|C,D$ is displayed by a tree if its restriction to those four leaves has that topology. $w_{\mathcal T}(q)$ is the number of gene trees displaying $q$. There are $\Theta(n^4)$ quartets on $n$ species. For a taxon set $\mathcal X$ (a subproblem) with $s$ taxa, the *quartet graph* consists of two complete weighted graphs $\mathcal B$ (bad edges) and $\mathcal G$ (good edges) on vertices in bijection with $\mathcal X$. Each quartet $A,B|C,D$ adds its weight to the bad edges $(A,B), (C,D)$ joining siblings and to the four good edges $(A,C), (A,D), (B,C), (B,D)$.

**Normalization.** A taxon of $\mathcal X$ is either a *singleton* (a single species) or an *artificial taxon*. An artificial taxon $M$ represents a set of species. In each gene tree, every leaf is relabeled by the taxon of $\mathcal X$ that contains its species. A quartet on taxa $M, N, O, P$ is weighted by

$$f(M,N|O,P) = \sum_{m \in M,\, n \in N,\, o \in O,\, p \in P} I(m)I(n)I(o)I(p)\, w_{\mathcal T}(m,n|o,p),$$

with species importance values $I$ summing to one within each taxon, so that each gene tree casts one vote per subset of four taxa. In the hierarchical scheme, if $T_Z$ is the rooted tree recording how the species of $Z$ were successively merged into artificial taxa, then $I(z) = \prod_{v \in \mathrm{path}(T_Z, z)} 1/\mathrm{outdeg}(v)$, down-weighting species each time they are relabeled. The *normalized* good and bad edge weights are the entries of $\mathcal G$ and $\mathcal B$ when each quartet contributes the weight $f$.

**Theorem.** The normalized good and bad edge weights can be computed directly from the gene trees by dynamic programming over each tree, without enumerating the $\Theta(n^4)$ quartets. For a subproblem with $s$ taxa, this constructs the normalized quartet graph in $O(s^2 n k)$ time.

## Depends on

- [Resolution of a taxon set induced by a tree](../../quartet-support-and-determination-of-trees-by-qu/induces.md)

## Proof depends on

- [Pair weight below a vertex equals g_0[u]](pair-weight-below-a-vertex-equals-g-0-u.md)
- [Good plus bad edge weight for two singletons](good-plus-bad-edge-weight-for-two-singletons.md)

## Expansion

Without normalization, quartets involving artificial taxa receive inflated weights from a single gene tree, which distorts later splits. Normalized weights restore one vote per gene tree and improved accuracy in simulations.

## Sources

- Y. Han and E. K. Molloy, "Improving quartet graph construction for scalable and accurate species tree estimation from gene trees", *Genome Research* (2023), section "TREE-QMC: efficient quartet graph construction" and Theorem 1 of its Supplemental Materials. <https://doi.org/10.1101/gr.277629.122> (PMC10538498)
