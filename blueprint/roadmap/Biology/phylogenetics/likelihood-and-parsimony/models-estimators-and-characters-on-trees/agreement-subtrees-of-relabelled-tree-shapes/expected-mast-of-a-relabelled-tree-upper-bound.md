# Expected MAST of a relabelled tree: upper bound

This page asks how large, on average, a maximum agreement subtree of a rooted binary tree and a uniformly random relabelling of its leaves can be as the number of leaves grows.

For rooted binary leaf-labelled trees $T_1,T_2$ on the same $n$ leaves, $\mathrm{mast}(T_1,T_2)$ is the largest $|Y|$ such that the restrictions $T_1|_Y$ and $T_2|_Y$ are isomorphic as leaf-labelled trees.

**Theorem.** Let $T_1$ be any rooted binary tree with $n$ leaves and let $T_2$ be obtained from $T_1$ by a uniformly random relabelling of its leaves (equivalently, $T_1,T_2$ are independent and uniform among labelled trees with the same tree shape). For every $\lambda>e\sqrt2$ there is $m$ such that $\mathbb{E}[\mathrm{mast}(T_1,T_2)]\le\lambda\sqrt n$ for all $n\ge m$.

## Expansion

1. Upper bound: by exchangeability the marginal of the induced subtree on any $s$-set is exchangeable, and the collision probability of an exchangeable law on rooted binary shapes with $s$ leaves is at most $2^{s-1}/s!$; a first-moment bound over all $\binom{n}{s}$ subsets gives $\mathbb{P}(\mathrm{mast}\ge s)\le\binom{n}{s}2^{s-1}/s!$, which vanishes for $s=\lambda\sqrt n$ with $\lambda>e\sqrt2$.

## Sources

- P. Misra, S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for a given tree shape*, SIAM Journal on Discrete Mathematics 33 (2019) 2316–2325, <https://doi.org/10.1137/18M1213695>; preprint arXiv:1809.04488 (Corollary 3.8).
