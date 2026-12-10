# TRACTION solves RF-OTRC

This page concerns TRACTION, a two-step method that corrects a gene tree against a binary reference tree. The method refines a gene tree that may be non-binary, and then adds the taxa that the gene tree is missing. The question is whether this procedure finds an RF-optimal refinement and completion, and how fast it runs.

**Problem (RF-OTRC).** Given a binary reference (species) tree $T$ on $S$ and an unrooted singly-labelled gene tree $t$ on $R\subseteq S$, possibly non-binary and missing taxa, find a binary tree $T'$ on $S$ with $T'|_R$ refining $t$ that minimizes $\mathrm{RF}(T',T)$.

**Notation.** Deleting an edge of an unrooted singly-labelled tree splits its leaf set into two parts, which is the bipartition of that edge. $C(\cdot)$ is the set of bipartitions of a tree. A tree $t_1$ refines $t$ if $t$ is obtained from $t_1$ by contracting a set of edges. A tree is binary (fully resolved) if no tree other than itself refines it. $T|_R$ is the minimal subgraph of $T$ connecting the leaves in $R$, with nodes of degree two suppressed. A bipartition $\pi$ of $R$ is compatible with $t$ if some tree $t_1$ has $C(t_1)=C(t)\cup\{\pi\}$. For singly-labelled trees on the same leaf set, $\mathrm{RF}$ is the number of bipartitions present in only one of the two trees. An exact RF-optimal completion method takes a binary $t$ on $R$ and returns a binary tree $T'$ on $S$ with $T'|_R=t$ that minimizes $\mathrm{RF}(T',T)$ (the RF-OTC problem). The linear-time completion step is Bansal's algorithm, and the quadratic one is OCTAL.

**Theorem.** (TRACTION.) First refine $t$ to a binary $t^*$ containing every bipartition of $T|_R$ compatible with $t$ (RF-optimal refinement); then add the missing taxa with any exact RF-optimal completion method. The result solves RF-OTRC, in $O(n^{1.5}\log n)$ time with a linear-time completion step or $O(n^2)$ with the quadratic one, where $n=|S|$.

## Depends on

- [RF-optimal refinement adds all compatible bipartitions](rf-optimal-refinement-adds-all-compatible-bipartitions.md)
- [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [RF-optimal refinement adds all compatible bipartitions](rf-optimal-refinement-adds-all-compatible-bipartitions.md)
- [Minimum completion RF distance via superleaves](minimum-completion-rf-distance-via-superleaves.md)

## Expansion

Equation 1 splits the completed distance into the restricted disagreement and a penalty of two per Type II superleaf. The refinement step minimizes the first term. It also minimizes the second, because a Type II superleaf can only become Type I when refinement creates a new shared edge at its attachment point, and all potentially shared edges are mutually compatible and are added together. The running time is dominated by $O(|R|^{0.5}\log|R|)$-time compatibility tests for each of the $O(|R|)$ edges of $T|_R$.

## Sources

- S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru, T. Warnow, "Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular Biology 15:1 (2020), Lemma 1 and Theorem 3, <https://doi.org/10.1186/s13015-019-0161-8>, PMCID: PMC6942343.
