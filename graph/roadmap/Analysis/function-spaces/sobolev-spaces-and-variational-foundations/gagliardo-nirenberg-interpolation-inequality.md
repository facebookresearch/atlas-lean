# Gagliardo–Nirenberg interpolation inequality

Intermediate derivative $L^p$ norms on $\mathbb{R}^n$ are controlled by a geometric mean of a higher-order derivative $L^r$ norm and the function's $L^q$ norm whenever the scaling and regularity constraints hold.

Let $n \ge 1$, let $0 \le j < m$ be integers, let $1 \le q, r \le \infty$, and let $\theta \in [j/m, 1]$ satisfy the dimensional scaling identity

$$
\frac{1}{p} = \frac{j}{n} + \theta\Bigl(\frac{1}{r} - \frac{m}{n}\Bigr) + \frac{1 - \theta}{q},
$$

with $1 \le p \le \infty$. Assume that if $m - j - n/r$ is a nonnegative integer and $1 < r < \infty$, then $\theta$ is restricted to $j/m \le \theta < 1$ (excluding the critical endpoint $\theta = 1$). Then there exists a constant $C = C(n, m, j, q, r, \theta) > 0$ such that for every $u \in W^{m,r}(\mathbb{R}^n) \cap L^q(\mathbb{R}^n)$,

$$
\|D^j u\|_{L^p(\mathbb{R}^n)} \le C \|D^m u\|_{L^r(\mathbb{R}^n)}^\theta \|u\|_{L^q(\mathbb{R}^n)}^{1-\theta}.
$$

The page assumes $u \in W^{m,r}(\mathbb{R}^n)$ and states only the range $1 \le p \le \infty$; Nirenberg's theorem needs only $D^m u \in L^r$ and also covers Hölder norms.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](gagliardo-nirenberg-sobolev-inequality-rn.md)
- [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md)
- [One-dimensional first-derivative interpolation inequality](one-dimensional-derivative-interpolation-inequality.md)
- [First-derivative interpolation inequality on $\mathbb{R}^n$](derivative-interpolation-inequality-on-rn.md)

## Expansion

- Prove that, for given $j < m$ with $m - j < n/r$, the inequality for every $\theta \in [j/m, 1]$ follows from its two extreme cases $\theta = j/m$ and $\theta = 1$ (stated without proof in Nirenberg, 1959, Lecture II, p. 126).
- Prove that the case $\theta = 1$ for every $j < m$ with $m - j < n/r$ follows from the case $j = 0$, $m = 1$ (stated without proof in Nirenberg, 1959, Lecture II, p. 126).
- Prove that the case $\theta = j/m$ for every $j < m$ follows from the case $j = 1$, $m = 2$ (stated without proof in Nirenberg, 1959, Lecture II, p. 129).
- Prove that for $j = 0$, $m = 1$, $r = n \ge 2$ and $1 \le q \le p < \infty$ there is a constant $C$ depending only on $n$, $q$ and $p$ such that every $u \in L^q(\mathbb{R}^n)$ with $D u \in L^n(\mathbb{R}^n)$ satisfies $\|u\|_{L^p(\mathbb{R}^n)} \le C \|D u\|_{L^n(\mathbb{R}^n)}^{1-q/p} \|u\|_{L^q(\mathbb{R}^n)}^{q/p}$ (stated without proof in Nirenberg, 1959, Lecture II, p. 129).

A complete decomposition requires separate pages for: (1) the one-dimensional ($n = 1$) derivative interpolation inequalities via Taylor expansion and scale optimization; (2) the base first-order case ($j = 0, m = 1$) combining the Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{R}^n$ with Hölder interpolation; (3) induction on derivative order $m$ and intermediate order $j$ via integration by parts and the base cases; and (4) the critical/exceptional endpoint analysis when $m - j - n/r \in \mathbb{N}_0$ ($1 < r < \infty$).

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, pp. 125–132.
