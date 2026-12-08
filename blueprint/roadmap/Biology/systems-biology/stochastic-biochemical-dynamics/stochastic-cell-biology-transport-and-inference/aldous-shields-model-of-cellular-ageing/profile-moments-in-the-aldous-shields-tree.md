# Profile moments in the Aldous–Shields tree

This page is about the Aldous–Shields random binary tree, where the splitting rate of a vertex decays geometrically with its depth. It asks for the expectation of the number of external vertices at a depth near $n$ at times of order $c^n$, and for the covariance between two such depths.

**Model.** Start with a single external vertex (the root, depth $0$) of the infinite binary tree. Each external vertex $u$ at depth $|u| = i$ splits at rate $c^{-i}$, becoming internal and creating two external children at depth $i+1$. Let $X_i(t)$ be the number of external vertices at depth $i$ at time $t$ (the profile). Fix $c > 1$ and set, for $k \ge 0$,

$$a_k = (-1)^k\frac{c^k}{(c-1)(c^2-1)\cdots(c^k-1)}, \qquad b_k = \frac{c^1c^2\cdots c^k}{(c-1)(c^2-1)\cdots(c^k-1)}, \qquad b_\infty = \prod_{l\ge1}(1 - c^{-l})^{-1},$$

with $a_0 = b_0 = 1$ and $a_k = b_k = 0$ for $k < 0$. For two sequences, $x_n \approx y_n$ means $x_n/y_n \to 1$ as $n \to \infty$. $\operatorname{Cov}$ denotes covariance and $\mathbb E$ denotes expectation.

**Theorem (profile moments).** For $t > 0$ and $i > -n$,
$$\mathbb E\big[X_{n+i}(tc^n)\big] = 2^{n+i}\sum_{k=0}^{n+i} a_k b_{n+i-k}\, e^{-c^{-i+k}t} \;\approx\; b_\infty\, 2^{n+i}\sum_{k=0}^\infty a_k\, e^{-c^{-i+k}t} \quad (n \to \infty),$$
and for $i, i' \in \mathbb Z$, $i \le i'$, the covariances satisfy, as $n \to \infty$,
$$\operatorname{Cov}\big[X_{n+i}(tc^n), X_{n+i'}(tc^n)\big] \;\approx\; a_{i,i'} \cdot \begin{cases} \dfrac{2}{2-c^2}\Big(\dfrac2c\Big)^{2n+i+i'}, & c < \sqrt2, \\ 2^n\, n\, \sqrt2^{\,i+i'}, & c = \sqrt2, \\ \dfrac{c^4}{2(c^2-1)(c^2-2)}\, 2^{n+i'} c^{i-i'}, & c > \sqrt2, \end{cases} \qquad a_{i,i'} = b_\infty^2 \sum_{k,k'=0}^\infty a_k a_{k'}\, e^{-c^{-i+k}t - c^{-i'+k'}t}\, c^{k+k'}.$$

So the covariances grow like $(2/c)^{2n}$ when $c < \sqrt2$, like $n\,2^n$ when $c = \sqrt2$, and like $2^n$ when $c > \sqrt2$. All three rates are $o(4^n)$, so the normalized profile $2^{-n}X_{n+i}(tc^n)$ concentrates around its mean for every $c > 1$.

The exact clause of the expectation corrects the source's (2.4). That equation prints $\mathbb E[X_{n+i}(tc^n)] = 2^{n+i}\sum_{k=0}^n a_kb_{n-k}e^{-c^{-i+k}t}$, and that form is false for $i \ne 0$. Take $c = 2$, $n = 1$, $i = 1$, $t = 1$. Solving $\frac{d}{dt}\mathbb E X_i = 2c^{-(i-1)}\mathbb E X_{i-1} - c^{-i}\mathbb E X_i$ gives $\mathbb E X_2(2) = 4\big(\frac83e^{-1/2} - 4e^{-1} + \frac43e^{-2}\big) \approx 1.305$, but the printed formula gives $4(2e^{-1/2} - 2e^{-1}) \approx 1.909$. The source's own solution of this linear system in its Section 4.2 gives $2^{n+i}\sum_{k=0}^{n+i}a_kb_{n+i-k}e^{-c^{-i+k}t}$, which is the form stated here and which returns $1.305$. The asymptotic clause is the source's.

## Expansion

The expected profile satisfies the linear system $\frac{d}{dt}\mathbb E X_i = 2c^{-(i-1)}\mathbb E X_{i-1} - c^{-i}\mathbb E X_i$. This system is triangular and is solved by sums of exponentials $e^{-c^{-j}t}$. The coefficients are $q$-binomial-type products in $q = 1/c$, and $b_\infty$ and $\sum_k a_k e^{-c^k s}$ are the resulting $q$-series. Second moments obey a similar closed system for pairs of depths. The three covariance regimes come from comparing two growth rates: the growth $2^n$ of the number of vertices, and the growth $(2/c)^{2n}$ of correlations inherited along shared ancestry.

## Sources

- Katharina Best, Peter Pfaffelhuber, "The Aldous-Shields model revisited with application to cellular ageing", Electronic Communications in Probability 15 (2010), 475–488, <https://doi.org/10.1214/ecp.v15-1581>. Published version of arXiv:1004.1581, cited next; the locator there refers to the arXiv version.
- Katharina Best, Peter Pfaffelhuber, "The Aldous-Shields model revisited (with application to cellular ageing)", arXiv (2010). Theorem 1 (eqs. (2.4)–(2.6)). <https://doi.org/10.48550/arXiv.1004.1581>
