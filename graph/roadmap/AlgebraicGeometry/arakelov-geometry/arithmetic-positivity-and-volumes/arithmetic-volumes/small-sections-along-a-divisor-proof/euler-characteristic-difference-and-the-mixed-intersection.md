# Euler characteristic difference and the mixed intersection

Let $X$ be a normal, generically smooth arithmetic variety of dimension $n$, and
$\bar{\mathcal{E}}$, $\bar{\mathcal{L}}$, $\bar{\mathcal{M}}$, $\bar{\mathcal{M}}'$ hermitian line
bundles on $X$, written additively, with $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ ample of
positive curvature. Assume there is a nonzero section $s \in \Gamma(\mathcal{M}')$ with $\lVert s
\rVert_{\sup} < 1$ such that every component of the Weil divisor $\operatorname{div}(s)$ is a
Cartier divisor. With $L^2$ norms for the probability measure induced by $\bar{\mathcal{L}}$, as
$N, j \to \infty$,

$$\chi_{L^2}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) -
\chi_{L^2}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}} + \bar{\mathcal{M}}') \ge
-\frac{\hat c_1(\bar{\mathcal{L}})^{n-1} \hat c_1(\bar{\mathcal{M}}')}{(n - 1)!} N^{n-1} +
O\Bigl(N^{n-2} \Bigl(\frac{N}{j} + \log j\Bigr)\Bigr).$$

## Proof

When $\operatorname{div}(s)$ is prime, the left side is the sum of $\chi_{L^2} - \chi_s$ for
$\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}$ and $\chi_s - \chi_{L^2}(\cdot +
\bar{\mathcal{M}}')$, bounded below by the
[comparison along a small section](euler-characteristic-comparison-along-a-small-section.md) and
the [comparison along its prime divisor](euler-characteristic-along-a-prime-divisor-of-a-small-section.md).
With $\operatorname{rank} \Gamma(N\mathcal{L}) = N^{n-1} \deg_{\mathcal{L}_\mathbb{Q}}(X_\mathbb{Q}) /
(n - 1)! + O(N^{n-2})$ and $d\mu = c_1(\bar{\mathcal{L}})^{n-1} / \deg$, the main terms combine to
$-\frac{N^{n-1}}{(n-1)!} \hat c_1(\bar{\mathcal{L}})^{n-1} \cdot (\operatorname{div}(s), -\log
|s|^2)$, that is $-\frac{N^{n-1}}{(n-1)!} \hat c_1(\bar{\mathcal{L}})^{n-1} \hat
c_1(\bar{\mathcal{M}}')$, and $N^{n-1}/j + N^{n-2} \log(N + j)$ is $O(N^{n-2}(N/j + \log j))$.

In general, write $\mathcal{M}' = \mathcal{M}_1 + \dots + \mathcal{M}_r$ and $s = s_1 \otimes
\dots \otimes s_r$ with each $\operatorname{div}(s_k)$ prime. Rescaling metrics, with a small
$\varepsilon > 0$, gives each $\mathcal{M}_k$ a metric with $\lVert s \rVert = \prod_k \lVert s_k
\rVert_k$ and every $\lVert s_k \rVert_{k, \sup} < 1$; applying the prime case to each step from
$\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}} + \bar{\mathcal{M}}_1 + \dots +
\bar{\mathcal{M}}_{k-1}$ to the next and summing over $k$ gives the inequality.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arithmetic-intersection-theory/arithmetic-variety.md), for arithmetic
  Euler characteristics
- [Positivity of hermitian line bundles](../../positivity-of-hermitian-line-bundles.md), for ample
  hermitian line bundles of positive curvature
- [Arithmetic degree and arithmetic intersection numbers](../../../arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for $\hat c_1(\bar{\mathcal{L}})^{n-1} \hat c_1(\bar{\mathcal{M}}')$

## Proof depends on

- [Euler characteristic comparison along a small section](euler-characteristic-comparison-along-a-small-section.md)
- [Euler characteristic along a prime divisor of a small section](euler-characteristic-along-a-prime-divisor-of-a-small-section.md)
- [Standard results of coherent cohomology on projective varieties](../../../../birational-geometry/standard-results-of-coherent-cohomology.md),
  items 2 and 3, for $\operatorname{rank} \Gamma(N\mathcal{L}) = N^{n-1}
  \deg_{\mathcal{L}_\mathbb{Q}}(X_\mathbb{Q}) / (n - 1)! + O(N^{n-2})$: by Serre vanishing the rank
  is the Euler characteristic of $N\mathcal{L}_\mathbb{Q}$ on $X_\mathbb{Q}$ for large $N$, whose
  Riemann–Roch polynomial has this leading term; a twist by a fixed line bundle changes only
  lower-order terms

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: §2.5.1 and
  Proposition 2.14, p. 25, with its proof, pp. 26–27. The arXiv version was read; it was not
  compared with the published text.
