# Tight 15k-9 kernel for TBR distance

This page asks how many leaves two unrooted binary phylogenetic trees can still have after the subtree and chain reductions, which preserve their tree bisection and reconnection (TBR) distance, have been applied exhaustively, and whether that number is attained.

An *unrooted binary phylogenetic tree* on a finite set $X$ with $|X|\ge2$ is a tree whose degree-one vertices (its leaves) are bijectively labelled by $X$ and whose other vertices have degree $3$. Let $T,T'$ be unrooted binary phylogenetic trees on a leaf set $X$. A *TBR move* deletes an edge of a tree and suppresses the resulting degree-2 vertices, which gives two trees. It then subdivides an edge of each of them by a new vertex (or takes the single vertex of a tree without edges) and joins these two vertices by a new edge. Let $d_{\mathrm{TBR}}(T,T')$ be their tree bisection and reconnection distance (the minimum number of TBR moves turning one into the other).

An *unrooted binary phylogenetic network* $N=(V,E)$ on $X$ is a simple connected graph whose degree-one vertices are bijectively labelled by $X$ and whose other vertices have degree $3$. Its reticulation number is $r(N)=|E|-(|V|-1)$, and $N$ *displays* a tree $T$ if $T$ is obtained from a subtree of $N$ by suppressing degree-2 vertices. The distance $d_{\mathrm{TBR}}(T,T')$ equals the unrooted hybridization number $h^u(T,T')=\min_N r(N)$, the minimum reticulation number of an unrooted binary phylogenetic network displaying both trees.

A *pendant subtree* is a tree on a proper subset of $X$ obtained by deleting a single edge. For distinct leaves $\ell_1,\dots,\ell_n$ with neighbours $p_1,\dots,p_n$, the sequence $(\ell_1,\dots,\ell_n)$ is an *$n$-chain* if $p_1,\dots,p_n$ is a path and $p_2,\dots,p_{n-1}$ is a simple path, so $p_1=p_2$ and $p_{n-1}=p_n$ are allowed. A pendant subtree or chain is *common* if it is one of both $T$ and $T'$. Two data-reduction rules preserve $d_{\mathrm{TBR}}$:

- **subtree reduction**: replace a maximal pendant subtree with at least two leaves common to $T$ and $T'$ by a single new leaf;
- **chain reduction**: replace a maximal common $n$-chain of leaves with $n\ge4$ by a correctly oriented common $3$-chain (three new leaves, oriented to preserve the direction of the chain).

A set $Y\subset X$ is a *cluster* of a tree if deleting one edge separates the leaves in $Y$ from those in $X-Y$, and it is *non-trivial* if $|Y|\ge2$. The *common-cluster reduction* decomposes $T,T'$ around a common non-trivial cluster into smaller tree pairs. It is repeated until the trees have no common non-trivial cluster, and then they are *cluster reduced*.

**Theorem.** Let $T,T'$ be unrooted binary phylogenetic trees on $X$. If $d_{\mathrm{TBR}}(T,T')\ge2$ and $S,S'$ on $X'$ are obtained from $T,T'$ by exhaustive subtree and chain reductions, then $|X'| \le 15\,d_{\mathrm{TBR}}(T,T') - 9$. The bound is tight: for every $k\ge2$ there are subtree- and chain-reduced pairs with $d_{\mathrm{TBR}}=k$ and exactly $15k-9$ leaves. It remains tight for $k\ge4$ even when the common-cluster reduction is also applied, so smaller kernels need genuinely new reduction rules.

This improves the earlier Allen-Steel bound $|X'|\le 28\,d_{\mathrm{TBR}}$.

## Expansion

1. A minimum network displaying both trees with $k$ reticulations, after deleting leaves, is a subdivision of an *unrooted generator*: a cubic multigraph with $3(k-1)$ edges and $2(k-1)$ vertices.
2. In a reduced pair, each generator edge (side) can carry only a bounded number of pendant leaves, since longer common chains or pendant subtrees would have been reduced. The TBR counting gives at most $15k-9$ leaves.
3. Tightness: explicit families $S_k,S'_k$ decorate every side of a generator to the maximum allowed while keeping the distance $k$.

## Sources

- S. Kelk, S. Linz, *A tight kernel for computing the tree bisection and reconnection distance between two phylogenetic trees*, arXiv:1811.06892 (Section 3, Theorem t:tbr-kernel; Section 4, Theorem t:TBR-tight). <https://doi.org/10.48550/arXiv.1811.06892> Published version: SIAM Journal on Discrete Mathematics, 33:1556-1574, 2019, <https://doi.org/10.1137/18M122724X>.
- B. L. Allen, M. Steel, Subtree transfer operations and their induced metrics on evolutionary trees, *Ann. Comb.* 5 (2001), 1–15 (Lemmas 3.6 and 3.7, the earlier $28\,d_{\mathrm{TBR}}$ kernel). <https://doi.org/10.1007/s00026-001-8006-8>
