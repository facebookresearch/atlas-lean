# Kingman's coalescent on the natural numbers

There is a process $(\Pi_t)_{t \ge 0}$ with values in the partitions of $\mathbb N = \{1, 2, \dots\}$,
unique in law, such that for every $n$ the restriction of $\Pi$ to $\{1, \dots, n\}$ is Kingman's
$n$-coalescent started from singletons, that is, has the finite-dimensional distributions of the
[path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with
[Kingman's partition rate matrix](partition-rate.md). It can be chosen so that every restriction has right-continuous
paths with left limits, and its law is invariant under finite permutations of $\mathbb N$.

## Depends on

- [Kingman's partition rate matrix](partition-rate.md)
- [Path process of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Kingman's n-coalescent](kingman-n-coalescent.md)
- [Definition of Kingman's coalescent on the natural numbers](kingman-coalescent.md)

## Proof depends on

- [Path laws of Kingman's coalescent on a finite sample are consistent under restriction](strong-path-level-restriction-consistency-of-the.md)
- [Kolmogorov extension theorem](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Expansion

- Construct coordinates indexed by $(m,q)$, where $m\ge1$ is an integer and $q\ge0$ is rational, and verify the finite-dimensional consistency needed for the Kolmogorov extension theorem using restriction in $m$ and marginalization in $q$. Verify its Polish-coordinate hypotheses without assuming that the whole path space $\mathbb N^{[0,\infty)}$ is Polish.
- Construct every finite restricted path at real times by right limits along rational times. Prove existence of these limits, right continuity and left limits, and almost-sure agreement with all rational-time coordinates simultaneously.
- Prove stochastic continuity of the finite chains: for every integer $n\ge1$ and $t\ge0$, the probability that a Kingman $n$-coalescent jumps in $(t,t+h]$ tends to $0$ as $h\downarrow0$. Use a stated result to identify the real-time finite-dimensional distributions of the right-limit construction with those of the [finite continuous-time Markov chain path](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with [Kingman's partition rate matrix](partition-rate.md).
- Prove that the law of $(\Pi_t)_{t\ge0}$ is invariant under every permutation of $\mathbb N$ that fixes all but finitely many integers.

## Sources

- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4>, Section 4, Theorems 3 and 4.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 2.1, Proposition 2.1 and the paragraph after it.
