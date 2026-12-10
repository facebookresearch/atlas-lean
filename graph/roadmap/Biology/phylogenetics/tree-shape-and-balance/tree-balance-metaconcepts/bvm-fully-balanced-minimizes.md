# The fully balanced tree minimizes the balance value metaconcept

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be increasing, let $\Phi^{\mathcal{B}}_f$ be the [balance value metaconcept](balance-value-metaconcept.md), and let $n=2^h$ with $h\ge0$. The fully balanced tree $T^{fb}_h$, the binary tree whose $2^h$ leaves all have depth $h$ (the one-vertex tree for $h=0$), minimizes $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$. If $f$ is strictly increasing, it is the unique minimizer.

## Depends on

- [Balance value metaconcept](balance-value-metaconcept.md)

## Proof depends on

- [Zero Colless index](../tree-balance-indices/colless-index-eq-zero-iff-2.md), for the fact that only the fully balanced tree has all balance values $0$.

## Expansion

The balance value sequence of $T^{fb}_h$ is $(0,\dots,0)$, and every other binary tree with $2^h$ leaves has a positive balance value, so its sorted sequence is entrywise at least as large and somewhere strictly larger; the source's Lemma 3.4 gives the minimization and, for strictly increasing $f$, uniqueness.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Theorem 3.6, part 2 (pp. 24–25), using Coronado et al. (2020, Corollary 1) as quoted on p. 7.
