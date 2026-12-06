# Expected MAST of exchangeable trees: upper bound

This page concerns the expected size of a maximum agreement subtree of two independent random rooted binary trees. The trees come from a distribution that is invariant under leaf relabelling, and sampling consistency is not assumed.

For rooted binary leaf-labelled trees $T_1,T_2$ on the same $n$ leaves, $\mathrm{mast}(T_1,T_2)$ is the largest $|Y|$ such that the restrictions $T_1|_Y$ and $T_2|_Y$ are isomorphic as leaf-labelled trees.

**Theorem.** For any *exchangeable* distribution on rooted binary trees with $n$ leaves (invariant under leaf relabelling, not necessarily sampling consistent), if $T_1,T_2$ are drawn independently from it, then for every $\lambda>e\sqrt2$, $\mathbb{E}[\mathrm{mast}(T_1,T_2)]\le\lambda\sqrt n$ for all large $n$.

## Expansion

1. Upper bound: by exchangeability the marginal of the induced subtree on any $s$-set is exchangeable, and the collision probability of an exchangeable law on rooted binary shapes with $s$ leaves is at most $2^{s-1}/s!$; a first-moment bound over all $\binom{n}{s}$ subsets gives $\mathbb{P}(\mathrm{mast}\ge s)\le\binom{n}{s}2^{s-1}/s!$, which vanishes for $s=\lambda\sqrt n$ with $\lambda>e\sqrt2$.

## Sources

- P. Misra, S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for a given tree shape*, SIAM Journal on Discrete Mathematics 33 (2019) 2316–2325, <https://doi.org/10.1137/18M1213695>; preprint arXiv:1809.04488 (Theorem 3.7).
