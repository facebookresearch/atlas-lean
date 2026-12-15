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

- Prove that, for every integer $n\ge1$, a process indexed by the rational times with the finite-dimensional laws of a Kingman $n$-coalescent almost surely has right limits along the rationals at every real time, and that these right limits form a path that is right continuous with left limits and agrees with the process at every rational time (not covered in Berestycki, Section 2.1.1).
- Prove that, for every integer $n\ge1$ and $t\ge0$, the probability that the canonical càdlàg Kingman $n$-coalescent (the version with right-continuous paths with left limits) jumps in $(t,t+h]$ tends to $0$ as $h\downarrow0$ (not covered in Berestycki, Section 2.1.1).
- Prove that, for every integer $n\ge1$, Kingman's partition rate matrix on the partitions of $\{1,\dots,n\}$ is invariant under relabelling by permutations of $\{1,\dots,n\}$ (Berestycki, Section 2.1.1).

## Sources

- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4>, Section 4, Theorems 3 and 4.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 2.1, Proposition 2.1 and the paragraph after it.
