# Maximum convex subcoloring problem

This page defines the optimization problem used to measure the discord between a rooted phylogenetic tree and a taxonomy at one fixed rank. It asks how many labelled leaves can be kept so that every taxonomic label occupies a connected region of the tree.

**Setting.** Let $T$ be a rooted phylogenetic tree with leaf set $L(T)$ and edge set $E(T)$, let $C$ be a finite set of colors, and let $\chi:F\to C$, $F\subseteq L(T)$, be a leaf coloring (e.g. taxonomic labels at a fixed rank). A color is **cut** by an edge if a leaf of that color occurs on both sides of the edge; $\tilde\chi(e)$ is the set of colors cut by $e\in E(T)$. The **badness** is $\beta=\max_e|\tilde\chi(e)|$, and $\chi$ is **convex** if $\beta\le1$ (each color occupies a connected region). A subcoloring restricts $\chi$ to $G\subseteq F$; its size is $|G|$.

**Definition.** The discord between the tree and the taxonomy at that rank is measured by Problem 1 (maximum convex subcoloring): Find a largest convex subcoloring of $\chi$, that is, a convex subcoloring of $\chi$ whose size $|G|$ is as large as possible.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Problem 1 (with Definitions 1–5), <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
