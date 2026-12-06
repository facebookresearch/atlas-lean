# The caterpillar maximizes the balance value metaconcept

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be increasing and let $\Phi^{\mathcal{B}}_f$ be the [balance value metaconcept](balance-value-metaconcept.md). For every $n\ge1$, the caterpillar $T^{cat}_n$ (the one-vertex tree for $n=1$, otherwise the binary tree with exactly one cherry) maximizes $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$. If $f$ is strictly increasing, it is the unique maximizer.

## Depends on

- [Balance value metaconcept](balance-value-metaconcept.md)

## Proof depends on

None.

## Expansion

The caterpillar has balance value sequence $(0,1,\dots,n-2)$. Attaching a cherry to a leaf raises each existing balance value by at most one and adds a balance value $0$, so by induction on $n$ every binary tree's sorted sequence is entrywise at most that of the caterpillar, and a tree other than the caterpillar has at least two cherries, hence a second entry $0<1$. Comparing sorted sequences entrywise then gives the maximization for increasing $f$ and uniqueness for strictly increasing $f$ (the source's Lemma 3.4). For $n\le3$ there is a single binary tree. Together with the [fully balanced minimization](bvm-fully-balanced-minimizes.md) this is the source's statement that $\Phi^{\mathcal{B}}_f$ is a binary imbalance index for every strictly increasing $f$. The special case $f(b)=b^2$ is on [Extremal values and moments of the quadratic Colless index](../../combinatorial-phylogenetics/quadratic-colless-index/extremal-values-and-moments-of-the-quadratic-colless-index.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Lemma 3.4 (p. 21) and Theorem 3.6, part 1 (pp. 24–25).
