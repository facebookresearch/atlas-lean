# The maxmin proportional auction

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), with the graded intervals and the functions $\hat w$ and $\bar\Pi$ of [the minmax information structure](the-minmax-information-structure.md), define the *aggregate allocation* $Q : [0, \infty) \to [0, 1]$ by $Q(0) = 0$ if $[0, b]$ is a graded interval for some $b > 0$; $Q(x) = C(a, b)\,x/N + D(a, b)/x^{N-1}$ if $x \in [a, b]$ for a graded interval $[a, b]$ with $a > 0$; and $Q(x) = 1$ otherwise, where

$$
C(a, b) = N\,\frac{b^{N-1} - a^{N-1}}{b^N - a^N}, \qquad D(a, b) = \frac{b - a}{b^N - a^N}\,a^{N-1}b^{N-1},
$$

with $C(0, b) = N/b$ and $D(0, b) = 0$ on a graded interval $[0, b]$. The *aggregate allocation sensitivity* is $\mu(x) = C(a, b)$ for $x \in [a, b)$ with $[a, b]$ a graded interval, and $\mu(x) = (N - 1)/x$ otherwise. Let

$$
\bar\lambda(v) = \bar\Pi + \int_0^\infty \mu(x) G_N(x)\,d\hat w(x) - \int_{\underline v}^{v} \mu\big(G_N^{-1}(H(\nu))\big)\,d\nu,
$$

let $\Xi(x) = \mu(x)\hat w(x) - \bar\lambda(\hat w(x)) - cQ(x)$, and let the *aggregate transfer* be $T(0) = \underline v\,Q(0)$ and, for $x > 0$,

$$
T(x) = \frac{1}{g_N(x)} \int_0^x \Xi(y) g_N(y)\,dy.
$$

The *maxmin proportional auction* $\bar M$ has message spaces $M_i = [0, \infty)$, allocation $q_i(m) = Q(0)/N$ and transfer $t_i(m) = T(0)/N$ if $\sum_j m_j = 0$, and, if $\sum_j m_j > 0$,

$$
q_i(m) = \frac{m_i}{\sum_j m_j}\,Q\Big(\sum_j m_j\Big), \qquad t_i(m) = \frac{m_i}{\sum_j m_j}\,T\Big(\sum_j m_j\Big).
$$

The *truthful strategies* $\bar\beta$ on $\bar S$ have each bidder send his signal as his message.

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)
- [The minmax information structure](the-minmax-information-structure.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Sections 3.4 (equations (10)–(12), pp. 1327–1328) and 4.1.2–4.1.3 (pp. 1330–1331), equations (16)–(19).
