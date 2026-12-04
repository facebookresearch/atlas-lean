# A strong maxmin solution when the good must be sold

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), a mechanism is *must-sell* if $\sum_i q_i(m) = 1$ for every $m$, and a *must-sell strong maxmin solution* is a triple $(M, S, \beta)$ with $M$ must-sell that satisfies the conditions of a [strong maxmin solution](strong-maxmin-solutions.md) with the first condition required only for must-sell mechanisms $M'$. With $\hat w$ and $\hat\gamma$ as for [the minmax information structure](the-minmax-information-structure.md), let $\hat S$ be the information structure with independent standard exponential signals and value function $\hat w(\sum_i s_i)$, let $\hat\mu(x) = (N - 1)/x$,

$$
\hat\Pi = \int_0^\infty \hat\gamma(x) g_{N-1}(x)\,dx, \qquad \hat\lambda(v) = \hat\Pi + \int_0^\infty \hat\mu(x) G_N(x)\,d\hat w(x) - \int_{\underline v}^{v} \hat\mu\big(G_N^{-1}(H(\nu))\big)\,d\nu,
$$

let $\hat\Xi(x) = \hat\mu(x)\hat w(x) - \hat\lambda(\hat w(x)) - c$, $\hat T(0) = \underline v$ and $\hat T(x) = g_N(x)^{-1}\int_0^x \hat\Xi(y) g_N(y)\,dy$ for $x > 0$, and let $\hat M$ have message spaces $[0, \infty)$, $\hat q_i(m) = 1/N$ and $\hat t_i(m) = \hat T(0)/N$ if $\sum_j m_j = 0$, and $\hat q_i(m) = m_i/\sum_j m_j$ and $\hat t_i(m) = (m_i/\sum_j m_j)\,\hat T(\sum_j m_j)$ otherwise. Then $\hat M$, $\hat S$ and the truthful strategies form a must-sell strong maxmin solution with profit guarantee $\hat\Pi$.

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)
- [Strong maxmin solutions](strong-maxmin-solutions.md)
- [The minmax information structure](the-minmax-information-structure.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Section 4.3, the must-sell definitions, equation (27) and Theorem 2 with its proof (pp. 1342–1343).
