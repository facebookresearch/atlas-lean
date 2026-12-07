# Reticulation limit laws in one-component TC nets

This page is about the number of reticulations of a one-component $d$-combining tree-child (TC) network drawn uniformly at random among those with $n$ leaves. It answers the question of which limit distribution this number has as $n$ tends to infinity, separately for $d = 2$, $d = 3$ and $d \ge 4$.

**Setting.** A rooted phylogenetic network with $n$ labeled leaves is *$d$-combining* ($d \ge 2$) if every internal vertex is either a tree vertex (indegree $1$, outdegree $2$) or a reticulation (indegree $d$, outdegree $1$); $d = 2$ is the usual bicombining case. It is *tree-child* if every non-leaf vertex has a child that is not a reticulation, and *one-component* if every reticulation is immediately followed by a leaf. A sequence of random variables converges in distribution to $X$ if their cumulative distribution functions converge to that of $X$ at every continuity point of the latter. $N(0,1)$ is the standard normal distribution. The modified Bessel function of the first kind is $I_v(a) = (a/2)^v \sum_{k \ge 0} \frac{1}{k!\,\Gamma(k+v+1)}\,\frac{a^{2k}}{4^k}$, and $\mathrm{Bessel}(1,2)$ is the distribution on the integers $k \ge 0$ with the probabilities given below.

**Theorem.** Let $R^{(d)}_n$ be the number of reticulations of a uniformly random one-component $d$-combining tree-child network with $n$ leaves. Then, as $n \to \infty$: for $d = 2$, $\big(R^{(2)}_n - n + \sqrt n\big)/(n/4)^{1/4} \to N(0,1)$ in distribution; for $d = 3$, $n - 1 - R^{(3)}_n \to \mathrm{Bessel}(1,2)$, i.e. $\mathbb{P}(\,\cdot = k) = \dfrac{1}{I_1(2)\,k!\,(k+1)!}$; for $d \ge 4$, $n - 1 - R^{(d)}_n \to 0$ in distribution.

## Expansion

Asymptotically, comparing $\mathrm{OTC}^{(d)}_{n,n-1-j}$ (the number of one-component networks with $n$ leaves and $n-1-j$ reticulations) with $\mathrm{OTC}^{(d)}_{n,n-1}$ via the closed form: for $d \ge 4$ only $j = 0$ survives, for $d = 3$ the ratios converge to $1/(j!(j+1)!)$, whose sum is $I_1(2)$, and for $d = 2$ the dominant $j$ is of order $\sqrt n$, producing the Gaussian fluctuations.

## Sources

- Yu-Sheng Chang, Michael Fuchs, Hexuan Liu, Michael Wallner and Guan-Ru Yu, "Enumerative and distributional results for d-combining tree-child networks", arXiv:2209.03850 (2022), Theorem 1.6, <https://doi.org/10.48550/arXiv.2209.03850>. Published version: Advances in Applied Mathematics 157 (2024) 102704, <https://doi.org/10.1016/j.aam.2024.102704>.
