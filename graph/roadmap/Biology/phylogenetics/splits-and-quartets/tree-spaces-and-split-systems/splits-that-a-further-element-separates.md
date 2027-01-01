# Splits that a further element separates

Let $X$ be a finite set and $\mathcal S$ a [split system](../../phylogenetic-diversity/is-split-system.md) on $X$. For $W\subseteq X$ let $C(W)$ be the set of the splits in $\mathcal S$ whose two sides both meet $W$. Let $W\subseteq X$ be nonempty and $b\in X\setminus W$. Then $C(W)\subseteq C(W\cup\{b\})$, and a split in $\mathcal S$ belongs to

$$
C(W\cup\{b\})\setminus C(W)
$$

if and only if its side that contains $b$ is disjoint from $W$.

So for every weighting $\lambda:\mathcal S\to\mathbb R$ the [split diversity](../../phylogenetic-diversity/split-pdgame.md) $P_\lambda(W)=\sum_{\sigma\in C(W)}\lambda(\sigma)$ has the increment

$$
P_\lambda(W\cup\{b\})-P_\lambda(W)=\sum\lambda(\sigma)
$$

over the splits $\sigma$ in $\mathcal S$ whose side that contains $b$ is disjoint from $W$. The splits need not be compatible. For $W=\varnothing$ the sets $C(W)$ and $C(W\cup\{b\})$ are empty, while every side is disjoint from $W$; so the criterion fails for every split in $\mathcal S$ if $\mathcal S\ne\varnothing$, and it is vacuous if $\mathcal S=\varnothing$.

## Depends on

- [Split system](../../phylogenetic-diversity/is-split-system.md)
- [Split-based phylogenetic diversity game](../../phylogenetic-diversity/split-pdgame.md)

## Proof depends on

- For finite sets $s\subseteq t$ and a real function $f$, the sum of $f$ over $t\setminus s$ is the sum over $t$ minus the sum over $s$ (`Finset.sum_sdiff_eq_sub` in Mathlib), for the increment

## Expansion

Compare the increment with the one in an account of the greedy algorithm for phylogenetic diversity.

## Sources

- V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Section 5: background, for the diversity of a split system.

The statement and its proof are derived here.
