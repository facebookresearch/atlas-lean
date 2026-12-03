# Mittag-Leffler towers have vanishing first derived limit

Let $R$ be a ring and $(B_n, d_n)_{n \in \mathbb{N}}$ an inverse system of $R$-modules. It satisfies the
Mittag-Leffler property if for each $n$ the images of the transition maps $B_{n+m} \to B_n$ are the same for all
sufficiently large $m$; every inverse system of finite abelian groups has this property. If $(B_n)$ satisfies the
Mittag-Leffler property, then its [first derived limit](first-derived-limit-of-a-tower.md) vanishes:

$$
\varprojlim\nolimits^1_n B_n = 0.
$$

In particular $\varprojlim^1_n B_n = 0$ for every inverse system of finite abelian groups.

## Expansion

Statement prerequisites:

- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for $\varprojlim^1$

Proof prerequisites:

- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for its description as the cokernel of
  $\mathrm{id} - d$, on which the proof works, starting from the case of surjective transition maps

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, the Mittag-Leffler property,
  pp. 138–139, and Proposition (2.7.4), p. 140, with its proof, pp. 140–141.
- The Stacks Project, <https://stacks.math.columbia.edu/tag/07KW>: Homology, Definition 12.31.2 (Tag 02N0), and
  More on Algebra, Lemma 15.88.1 (Tag 07KW), part (3).
