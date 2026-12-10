# Tight 9k-4 cluster-reduced hybridization kernel

This page asks how many leaves two rooted binary phylogenetic trees can have, measured against their hybridization number, when they share no pendant subtree with at least two leaves, no rooted chain of length at least three and no non-trivial cluster, and whether that number is attained.

A *rooted binary phylogenetic network* $N$ on $X$ is a rooted acyclic digraph without parallel edges. Its root has out-degree $2$, its leaves (out-degree $0$, in-degree $1$) are bijectively labelled by $X$, and every other vertex has in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$ (a *reticulation*). $r(N)$ is its number of reticulations, and $N$ is a *rooted binary phylogenetic tree* if $r(N)=0$. If $(u,v)$ is an edge, then $u$ is a parent of $v$ and $v$ is a child of $u$. For a leaf $\ell$, $p_\ell$ is the parent of $\ell$. $N$ *displays* a tree if the tree is obtained from a subtree of $N$ by suppressing vertices of in-degree one and out-degree one. A *pendant subtree* is a subtree obtained by deleting a single edge.

Let $S,S'$ be rooted binary phylogenetic trees on $X$ (root of out-degree $2$) with hybridization number $h(S,S')\ge1$, the minimum number of reticulations of a rooted binary phylogenetic network displaying both. $S,S'$ are *subtree reduced* if they have no common pendant subtree with at least two leaves, and *chain reduced* if they have no common rooted $n$-chain with $n\ge3$, where $(\ell_1,\dots,\ell_n)$ is a rooted $n$-chain of $S$ if $p_{\ell_1}=p_{\ell_2}$ or $p_{\ell_1}$ is a child of $p_{\ell_2}$, and $p_{\ell_i}$ is a child of $p_{\ell_{i+1}}$ for $2\le i\le n-1$. They are *cluster reduced* if they have no common non-trivial cluster, a set $Y\subsetneq X$ with $|Y|\ge2$ that is the set of leaf descendants of a vertex.

**Theorem.** Let $S,S'$ be rooted binary phylogenetic trees on $X$ with $h(S,S')\ge1$ that are subtree and chain reduced. If in addition they are cluster reduced (no common non-trivial cluster), then $|X|\le 9h(S,S')-4$, and this bound is tight.

## Expansion

1. In a reduced pair, each generator edge (side) can carry only a bounded number of pendant leaves, since longer common chains or pendant subtrees would have been reduced. The rooted analysis gives $9k-2$.
2. For cluster-reduced instances the root side cannot carry leaves, which removes two leaves in the rooted case.

## Sources

- S. Kelk, S. Linz, *A tight kernel for computing the tree bisection and reconnection distance between two phylogenetic trees*, arXiv:1811.06892 (Section 5, Lemma l:r-hybrid-scc and the trees $R_k,R'_k$ showing tightness). <https://doi.org/10.48550/arXiv.1811.06892> Published version: SIAM Journal on Discrete Mathematics, 33:1556-1574, 2019, <https://doi.org/10.1137/18M122724X>.
