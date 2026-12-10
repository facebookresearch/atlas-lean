# Recursion solving maximum convex subcoloring

This page gives the running time of a dynamic program that finds a largest convex subcoloring of a leaf-colored rooted tree. The time is expressed in terms of the tree size, the maximum degree of the tree and the badness of the coloring.

**Setting.** Let $T$ be a rooted phylogenetic tree with $n$ leaves, leaf set $L(T)$ and maximum degree $d$. Let $C$ be a finite set of colors, and let $\chi:F\to C$, $F\subseteq L(T)$, be a leaf coloring (e.g. taxonomic labels at a fixed rank). A color is **cut** by an edge if a leaf of that color occurs on both sides of the edge; $\tilde\chi(e)$ is the set of colors cut by $e$. The **badness** is $\beta=\max_e|\tilde\chi(e)|$, and $\chi$ is **convex** if $\beta\le1$. A subcoloring restricts $\chi$ to $G\subseteq F$; its size is $|G|$. Problem 1 is: find a largest convex subcoloring of $\chi$.

**Color allocations.** For an internal node $i$, let $t(i)$ be the ordered tuple of its children, with $t(i)_j$ its $j$-th child. For any node $j$, let $\kappa(j)$ be the colors cut by the edge above $j$ (empty at the root). An almost partition of $Y\subseteq C$ is $(b,\pi)$ with $b\in C$ and $\pi$ a tuple of color sets, such that $\bigcup_j\pi_j=Y$ and $\bigcup_{j<j'}\pi_j\cap\pi_{j'}\subseteq\{b\}$. A legal allocation at $i$ for a set $X\subseteq\kappa(i)$ entering from above and parent color $c$ is an almost partition of the colors in play $X\cup\big(\bigcup_{j\in t(i)}\kappa(j)\setminus\kappa(i)\big)$ with $\pi_j\subseteq\kappa(t(i)_j)$ and $b=c$ whenever $c\in X$. The set of these is $\Delta(i,c,X)$. An implicit subcoloring is a compatible choice of legal allocations at all internal nodes, so that the allocation at each internal child $t(i)_j$ is legal for $(t(i)_j,b(i),\pi(i)_j)$.

**Questions.** A question at a node $i$ is a pair $(c,X)$ with $c\in C$ and $X\subseteq\kappa(i)$. Its answer size $\omega_i(c,X)$ is $|X|$ when $i$ is a leaf. Otherwise it is the maximum of $\sum_j\omega_{t(i)_j}(b,\pi_j)$ over $(b,\pi)\in\Delta(i,c,X)$. The recursion starts at the root with the question $(c,\emptyset)$ for every color $c$.

**Theorem.** Maximizing over implicit subcolorings by recursion on questions $(c,X)$ at each node solves Problem 1 in time

$$O\big(n\,d\,\beta^2\,2^{d+\beta}\,(d-1)^{d\beta/2}\big),$$

which is favourable for nearly bifurcating trees with moderate badness.

## Expansion

Only colors cut by nearby edges need to be tracked, and each color in play is cut by at least two edges at the node, so at most $d\beta/2$ colors are in play; enumerating their allocations to the $d-1$ children and the placement of $b$ gives the per-node factor, and there are $O(n)$ nodes.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Theorem 1, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
