# Proliferating fraction in Aldous–Shields ageing

This page is about a variant of the Aldous–Shields tree used as a model of cellular ageing. In this variant, cells beyond a maximal generation stop dividing. The page asks what fraction of the cells still proliferate at times of order $c^h$ when the maximal depth $h$ is large.

**Cellular ageing.** Fix $c > 1$, a maximal depth $h$ and a time scale $r > 0$. Start with a single external vertex (the root, depth $0$) of the binary tree. An external vertex $u$ at depth $|u| \le h$ splits at rate $r c^{-|u|}$, becoming internal and creating two external children at depth $|u|+1$. Vertices at depth $h+1$ are senescent and never split. Let $Z^p(t)$ count the proliferating external vertices (depth $\le h$) at time $t$, and let $Z^s(t)$ count the senescent external vertices (depth $h+1$). Let $L(t) = Z^p(t)/(Z^p(t) + Z^s(t))$. For $k \ge 0$, set

$$a_k = (-1)^k\frac{c^k}{(c-1)(c^2-1)\cdots(c^k-1)},$$

with $a_0 = 1$.

**Theorem (frequency of replicating cells).** For every $t > 0$, in probability, for the process with time scale $r = 1$,
$$\lim_{h\to\infty} L(tc^h) = \frac{\sum_{i\ge0}\sum_{k\ge0} 2^{-i}a_k\, e^{-c^{i+k}t}}{\sum_{i\ge0}\sum_{k\ge0} a_k\big(2^{-i}e^{-c^{i+k}t} + 2\,e^{-c^{-i-1+k}t}\big)}.$$

For $r = 1$, this is the source's (3.2) as printed. For a general time scale $r$, every splitting rate is $r$ times the rate of the process with $r = 1$. So the process with time scale $r$ at time $s$ has the same law as the process with $r = 1$ at time $rs$. Hence the limit of $L(tc^h)$ is the formula above with $t$ replaced by $rt$, that is, with exponents $-c^{i+k}rt$ and $-c^{-i-1+k}rt$. The source's (3.2) prints these exponents as $-c^{i+k}t/r$ and $-c^{-i-1+k}t/r$. The limit for $r = 1$ is not constant in $t$, so the printed $t/r$ gives a different value when $r \ne 1$.

## Depends on

- [Profile moments in the Aldous–Shields tree](profile-moments-in-the-aldous-shields-tree.md)

## Proof depends on

- [Profile moments in the Aldous–Shields tree](profile-moments-in-the-aldous-shields-tree.md)

## Expansion

Below depth $h+1$, the ageing tree coincides with the Aldous–Shields tree. So $Z^p$ and $Z^s$ at time $tc^h$ are sums of profile values, and the means of these values are given by [Profile moments in the Aldous–Shields tree](profile-moments-in-the-aldous-shields-tree.md). These sums concentrate, so the limit is the ratio of means.

## Sources

- Katharina Best, Peter Pfaffelhuber, "The Aldous-Shields model revisited with application to cellular ageing", Electronic Communications in Probability 15 (2010), 475–488, <https://doi.org/10.1214/ecp.v15-1581>. Published version of arXiv:1004.1581, cited next; the locators there refer to the arXiv version.
- Katharina Best, Peter Pfaffelhuber, "The Aldous-Shields model revisited (with application to cellular ageing)", arXiv (2010). Definitions 3.1 and 3.2, Theorem 2 (eq. (3.2)). <https://doi.org/10.48550/arXiv.1004.1581>
