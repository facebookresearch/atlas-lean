# Asymptotic count of one-component TC networks

This page is about the total number of one-component $d$-combining tree-child (TC) networks with $n$ leaves. It answers the question of how this number grows as $n$ tends to infinity, separately for $d = 2$, $d = 3$ and $d \ge 4$.

**Setting.** A rooted phylogenetic network with $n$ labeled leaves is *$d$-combining* ($d \ge 2$) if every internal vertex is either a tree vertex (indegree $1$, outdegree $2$) or a reticulation (indegree $d$, outdegree $1$); $d = 2$ is the usual bicombining case. It is *tree-child* if every non-leaf vertex has a child that is not a reticulation, and *one-component* if every reticulation is immediately followed by a leaf. Let $\mathrm{OTC}^{(d)}_{n,k}$ be the number of one-component $d$-combining tree-child networks with $n$ leaves and $k$ reticulations ($0 \le k \le n-1$), and let $\mathrm{OTC}^{(d)}_n = \sum_{k=0}^{n-1} \mathrm{OTC}^{(d)}_{n,k}$ be their total number with $n$ leaves. We write $a_n \sim b_n$ when $a_n / b_n \to 1$ as $n \to \infty$. The modified Bessel function of the first kind is $I_v(a) = (a/2)^v \sum_{k \ge 0} \frac{1}{k!\,\Gamma(k+v+1)}\,\frac{a^{2k}}{4^k}$.

**Theorem.** Asymptotics of $\mathrm{OTC}^{(d)}_n = \sum_k \mathrm{OTC}^{(d)}_{n,k}$, as $n \to \infty$: (1) $d = 2$: $\displaystyle \mathrm{OTC}^{(2)}_n \sim \frac{1}{4\pi\sqrt{e}}\,(n!)^2\,2^n\,e^{2\sqrt n}\,n^{-9/4}$ (a stretched exponential). (2) $d = 3$: $\displaystyle \mathrm{OTC}^{(3)}_n \sim I_1(2)\,\mathrm{OTC}^{(3)}_{n,n-1} \sim \frac{I_1(2)\sqrt3}{9\pi}\,(n!)^3\Big(\frac92\Big)^n n^{-3}$, with $I_1$ the modified Bessel function of the first kind. (3) $d \ge 4$: $\displaystyle \mathrm{OTC}^{(d)}_n \sim \mathrm{OTC}^{(d)}_{n,n-1} \sim \frac{d!}{d^{\,d-1/2}(2\pi)^{(d-1)/2}}\,(n!)^d\Big(\frac{d^d}{d!}\Big)^n n^{3(1-d)/2}$.

## Expansion

Asymptotically, comparing $\mathrm{OTC}^{(d)}_{n,n-1-j}$ with $\mathrm{OTC}^{(d)}_{n,n-1}$ via the closed form: for $d \ge 4$ only $j = 0$ survives, for $d = 3$ the ratios converge to $1/(j!(j+1)!)$, whose sum is $I_1(2)$, and for $d = 2$ the dominant $j$ is of order $\sqrt n$, producing the factor $e^{2\sqrt n}$.

## Sources

- Yu-Sheng Chang, Michael Fuchs, Hexuan Liu, Michael Wallner and Guan-Ru Yu, "Enumerative and distributional results for d-combining tree-child networks", arXiv:2209.03850 (2022), Theorem 1.5, <https://doi.org/10.48550/arXiv.2209.03850>. Published version: Advances in Applied Mathematics 157 (2024) 102704, <https://doi.org/10.1016/j.aam.2024.102704>.
