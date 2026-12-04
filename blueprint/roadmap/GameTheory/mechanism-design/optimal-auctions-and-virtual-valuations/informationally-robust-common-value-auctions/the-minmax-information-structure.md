# The minmax information structure

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), the *fully revealing value function* is $\hat w(x) = H^{-1}(G_N(x))$ and the *fully revealing gains function* is $\hat\gamma(x) = \hat w(x) - c$, for $x \ge 0$. Let

$$
\hat\Gamma(x) = \int_0^x \hat\gamma(y) g_N(y)\,dy, \qquad E(x) = \int_0^x e^y g_N(y)\,dy;
$$

$E$ is strictly increasing with a continuous inverse. Let $\Gamma = \operatorname{cav}(\hat\Gamma \circ E^{-1}) \circ E$, where $\operatorname{cav}$ denotes the smallest concave function lying everywhere above its argument, and let $\bar\gamma(x) = \Gamma'(x)/g_N(x)$, with the right derivative, and $\bar w = \bar\gamma + c$; these are the *graded gains function* and the *graded value function*. A *graded interval* is an interval $[a, b]$ with $a < b$, $\Gamma = \hat\Gamma$ at $a$ and at $b$, and $\Gamma > \hat\Gamma$ on $(a, b)$.

The *minmax information structure* $\bar S$ has signal spaces $S_i = [0, \infty)$, signals drawn independently from the standard exponential distribution, $\pi(ds) = e^{-\sum_i s_i}\,ds$, and value function $w(s) = \bar w(\sum_i s_i)$; the aggregate signal $\sum_i s_i$ has density $g_N$. Its *profit guarantee* is

$$
\bar\Pi = \int_0^\infty \bar\gamma(x) g_{N-1}(x)\,dx.
$$

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Sections 3.2 (equation (3), p. 1323) and 4.1.1 (pp. 1329–1330), equations (14)–(15).
