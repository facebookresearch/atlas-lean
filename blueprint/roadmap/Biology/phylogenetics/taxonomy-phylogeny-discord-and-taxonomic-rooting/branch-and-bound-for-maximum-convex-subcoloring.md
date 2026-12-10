# Branch-and-bound for maximum convex subcoloring

This page concerns pruning the dynamic program for the maximum convex subcoloring problem. At each node, the candidate color allocations are tried in order of an upper bound, and the search stops early when no remaining candidate can do better.

**Setting.** Let $T$ be a rooted phylogenetic tree with leaf set $L(T)$, let $C$ be a finite set of colors, and let $\chi:F\to C$, $F\subseteq L(T)$, be a leaf coloring. A color is **cut** by an edge if a leaf of that color occurs on both sides of the edge, and $\chi$ is **convex** if no edge cuts two or more colors. A subcoloring restricts $\chi$ to $G\subseteq F$; its size is $|G|$. Problem 1 is: find a largest convex subcoloring of $\chi$.

**Color allocations.** For an internal node $i$, let $t(i)$ be the ordered tuple of its children, with $t(i)_j$ its $j$-th child. For any node $j$, let $\kappa(j)$ be the colors cut by the edge above $j$ (empty at the root). An almost partition of $Y\subseteq C$ is $(b,\pi)$ with $b\in C$ and $\pi$ a tuple of color sets, such that $\bigcup_j\pi_j=Y$ and $\bigcup_{j<j'}\pi_j\cap\pi_{j'}\subseteq\{b\}$. A legal allocation at $i$ for a set $X\subseteq\kappa(i)$ entering from above and parent color $c$ is an almost partition of the colors in play $X\cup\big(\bigcup_{j\in t(i)}\kappa(j)\setminus\kappa(i)\big)$ with $\pi_j\subseteq\kappa(t(i)_j)$ and $b=c$ whenever $c\in X$. The set of these is $\Delta(i,c,X)$, and $\Delta(i)$ is their union over all $c$ and $X$.

**The recursion.** A question at a node $i$ is a pair $(c,X)$ with $c\in C$ and $X\subseteq\kappa(i)$. Its answer size $\omega_i(c,X)$ is $|X|$ at a leaf. At an internal node it is the maximum over $(b,\pi)\in\Delta(i,c,X)$ of $\tilde\omega_i(b,\pi)=\sum_j\omega_{t(i)_j}(b,\pi_j)$, and $\varphi_i(c,X)$ is an allocation that attains this maximum. An admissible upper bound is a function $\nu_i$ with $\nu_i(b,\pi)\ge\tilde\omega_i(b,\pi)$ for all $(b,\pi)\in\Delta(i)$.

**Algorithm 1.** For a question $(c,X)$ at an internal node $i$, do these steps:

1. Sort $\Delta(i,c,X)$ in decreasing order of $\nu_i$.
2. Start with $q=0$, and go down the list. For each allocation $(b,\pi)$, compute $\tilde\omega_i(b,\pi)$ and set $q$ to it if it is larger. Stop as soon as $q\ge\nu_i(b',\pi')$ for the next allocation $(b',\pi')$.
3. Let $\varphi_i(c,X)$ be the allocation that gave $q$.

**Theorem.** An admissible upper bound on subtree answers turns the recursion into an exact branch-and-bound (Algorithm 1), so that it still solves Problem 1.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Algorithm 1, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
