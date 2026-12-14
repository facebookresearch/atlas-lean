# Kingman's coalescent on the natural numbers

Let $\mathbb N=\{1,2,\ldots\}$ and let $\mathcal P$ be the set of [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $\mathbb N$. There exists a process $(\Pi_t)_{t\ge0}$ with values in $\mathcal P$, unique in law, such that, for every integer $n\ge1$, its restriction $(\Pi_t|_{[n]})_{t\ge0}$ to $[n]=\{1,\ldots,n\}$ has the law of a [Kingman $n$-coalescent](kingman-n-coalescent.md) started from the partition into singletons. This process satisfies the [definition of Kingman's coalescent on the natural numbers](kingman-coalescent.md).

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Set partitions of a labeled sample](sample-partition.md)
- [Kingman's n-coalescent](kingman-n-coalescent.md)
- [Definition of Kingman's coalescent on the natural numbers](kingman-coalescent.md)

## Proof depends on

- [Path laws of Kingman's coalescent on a finite sample are consistent under restriction](strong-path-level-restriction-consistency-of-the.md)
- [Kolmogorov extension theorem](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- Berestycki, Proposition 2.1 and the following paragraph: consistent cylinder restrictions and the least-element encoding of a partition.

## Expansion

Find settled source statements for the following additional claims and construction steps:

- Construct coordinates indexed by $(m,q)$, where $m\ge1$ is an integer and $q\ge0$ is rational, and verify the finite-dimensional consistency needed for the Kolmogorov extension theorem using restriction in $m$ and marginalization in $q$. Verify its Polish-coordinate hypotheses without assuming that the whole path space $\mathbb N^{[0,\infty)}$ is Polish.
- Construct every finite restricted path at real times by right limits along rational times. Establish existence of these limits, right continuity and left limits, and almost-sure agreement with all rational-time coordinates simultaneously.
- Establish stochastic continuity of the finite chains: for every integer $n\ge1$ and $t\ge0$, the probability that a Kingman $n$-coalescent jumps in $(t,t+h]$ tends to $0$ as $h\downarrow0$. Use a stated result to identify the real-time finite-dimensional distributions of the right-limit construction with those of the [finite continuous-time Markov chain path](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with [Kingman's partition rate matrix](partition-rate.md).
- Establish that the law of $(\Pi_t)_{t\ge0}$ is invariant under every permutation of $\mathbb N$ that fixes all but finitely many integers.

Berestycki's Proposition 2.1 and the following paragraph state existence and uniqueness in law and describe the use of consistent cylinder restrictions. They do not state the right-limit modification, stochastic continuity, or invariance under finite permutations required above. Kingman (1982), Section 4, Theorems 3 and 4, where the coalescent on the natural numbers was first constructed, is the source to check for these steps.

## Sources

- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4>, Section 4, Theorems 3 and 4.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), Section 2.1.1 (Consistency), Proposition 2.1 and the following paragraph, arXiv copy PDF pp. 32–33, <https://arxiv.org/abs/0909.3985>.
