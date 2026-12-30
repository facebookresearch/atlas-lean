# Sankoff's recursion and backtracking for one column

Consider the [weighted parsimony cost of one column](weighted-column-parsimony.md) on a finite rooted tree $T$ with root $r$ and at least two children per internal vertex. Let $S$ be the finite nonempty state set and $\sigma$ the observed leaf states. Suppose the cost on every edge $e$ is $d_e=d$, where $d:S\times S\to\mathbb R_{\ge 0}$ is symmetric.

For a vertex $u$ and state $a$, let $C_u(a)$ be the minimum cost of an extension on the subtree rooted at $u$ with $u$ labelled $a$. Count only edges in that subtree and take an infeasible minimum to be $+\infty$. At a leaf $\ell$, $C_\ell(\sigma(\ell))=0$ and all other entries are $+\infty$. At an internal vertex $u$ with child set $B(u)$, the recursion is

$$C_u(a)=\sum_{v\in B(u)}\min_{b\in S}\bigl(d(a,b)+C_v(b)\bigr).$$

The column cost is $\gamma_T(\sigma,d)=\min_{a\in S}C_r(a)$. Backtracking gives exactly the extensions attaining this minimum: choose a minimizing state for $r$, then for each child $v$ of a vertex already labelled $a$, choose any state $b$ minimizing $d(a,b)+C_v(b)$. Each choice in a tie is allowed. For a tree consisting of one leaf, the root choice alone gives the observed state.

## Depends on

- [Finite rooted tree without unary vertices](../../../../phylogenetics/tree-shape-and-balance/tree-balance-metaconcepts/rooted-tree.md)
- [Weighted parsimony cost of one column](weighted-column-parsimony.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For $N$ leaves and $k=|S|$ states, computing the score and one optimal labelling takes $O(Nk^2)$ time and space for one column (§5.3, p. 29, with one character).

## Sources

- Bielefeld University, *Algorithms for Phylogenetic Reconstructions*, [Summer 2019 lecture notes](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf), §5.3, p. 29 (cost assumptions, recovery of all optima and complexity) and p. 30, steps 1–2 (subtree minima, root choice and child choices).
