# Key-independent optimality

For an access sequence $X$ of length $m$ on $[n]$ and a uniformly random permutation $\pi$ of $[n]$, let $\pi(X)$ be $X$ with every key relabeled by $\pi$. Then $\mathbb{E}_\pi[\mathrm{OPT}(\pi(X))] = O(\mathrm{WS}(X) + n \log n)$, and any BST satisfying the working-set bound, splay trees in particular, has cost $O(\mathrm{WS}(X) + n\log n)$ on every $\pi(X)$. Iacono's key-independent optimality theorem asserts the matching lower bound, so that such a BST is within a constant factor of $\mathbb{E}_\pi[\mathrm{OPT}(\pi(X))]$ up to the additive term; that lower bound is not claimed here. Chalermsook, Goswami, Kozma, Mehlhorn and Saranurak (Theorem 11) state the lower bound with the additive $n\log n$, which they note is missing from Iacono's statement.

## Proof sketch

The working-set bound $\mathrm{WS}(X)$ is invariant under relabeling keys, so $\mathrm{WS}(\pi(X)) = \mathrm{WS}(X)$ for every $\pi$, and splay trees serve $\pi(X)$ at cost $O(\mathrm{WS}(\pi(X)) + n\log n)$ by the working-set theorem; $\mathrm{OPT}(\pi(X))$ is at most this cost, and so is its expectation over $\pi$.

## Expansion

Derived here, not stated by the cited sources: the lower bound needs at least the hypothesis that $X$ accesses every key of $[n]$: for $X = (1, \dots, 1)$ with $m = n$, $\mathrm{OPT}(\pi(X)) \le 3n$ while $\mathrm{WS}(X) + n\log n \ge n\log n$.

## Depends on

- [Dynamic finger bound](dynamic-finger-bound.md)
- [The binary search tree access model](../dynamic-optimality/the-binary-search-tree-access-model.md)
- [Splay operation](../splay-tree/splay.md)

## Proof depends on

- [Working-set theorem for splay trees](../splay-tree-locality-theorems/working-set-theorem.md)

## Sources

- John Iacono, "Key-Independent Optimality", Algorithmica 42(1) (2005); ISAAC (2002).
- Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn, Thatchaphol Saranurak, "The Landscape of Bounds for Binary Search Trees", arXiv:1603.04892, Section 3.3, Theorem 11 and footnote 1 (the term $n \log n$ is missing in Iacono's statement).
