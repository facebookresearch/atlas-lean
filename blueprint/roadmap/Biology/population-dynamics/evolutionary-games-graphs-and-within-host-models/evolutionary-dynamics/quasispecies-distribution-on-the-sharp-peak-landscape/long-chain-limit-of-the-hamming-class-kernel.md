# Long-chain limit of the Hamming class kernel

This page is about the mutation kernel between Hamming classes in Eigen's quasispecies model on binary sequences. It asks what this kernel becomes when the chain length grows and the per-site mutation probability shrinks, while the mean number of mutations per replication stays fixed.

**Setting.** Genotypes are binary sequences of length $\ell$. Each site mutates independently with probability $q\in(0,1)$ at replication. Fix a master sequence $w^*$. The Hamming class $\mathcal H_k$ is the set of genotypes at Hamming distance $k$ from $w^*$, that is, the genotypes that differ from $w^*$ at exactly $k$ sites. For $b,c\in\{0,\dots,\ell\}$ the class mutation kernel is

$$
M_H(b,c)=\mathbb{P}(b-X+Y=c),
$$

where $X\sim\mathrm{Bin}(b,q)$ and $Y\sim\mathrm{Bin}(\ell-b,q)$ are independent binomial random variables. Here $\mathrm{Bin}(n,q)$ is the law of the number of successes in $n$ independent trials with success probability $q$.

**Long-chain regime.** The limit is taken as $\ell\to\infty$, $q\to0$, $\ell q\to a\in(0,\infty)$. So $a$ is the limiting mean number of mutations per replication.

**Lemma.** Let $b,c\ge0$ be fixed integers. As $\ell\to\infty$, $q\to0$, $\ell q\to a\in(0,\infty)$, $M_H(b,c)\to e^{-a}a^{c-b}/(c-b)!$ for $c\ge b$ and $0$ otherwise.

## Depends on

None.

## Proof depends on

None.

## Sources

- Raphaël Cerf, Joseba Dalmau, *The quasispecies distribution*, arXiv (2016). Section 6 (Long chain regime), Lemma 6.1. <https://doi.org/10.48550/arXiv.1609.05738> Published version: R. Cerf and J. Dalmau, The Quasispecies Equation and Classical Population Models, Springer (2022), <https://doi.org/10.1007/978-3-031-08663-2>.
