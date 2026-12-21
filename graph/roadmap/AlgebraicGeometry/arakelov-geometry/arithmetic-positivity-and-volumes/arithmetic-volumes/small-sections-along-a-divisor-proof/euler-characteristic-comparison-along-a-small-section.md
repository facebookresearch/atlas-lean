# Euler characteristic comparison along a small section

Let $X$ be a generically smooth arithmetic variety of dimension $n$, and $\bar{\mathcal{E}}$,
$\bar{\mathcal{L}}$, $\bar{\mathcal{M}}$, $\bar{\mathcal{M}}'$ hermitian line bundles on $X$,
written additively, such that $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ have positive curvature
at infinity. Let $s \in \Gamma(\mathcal{M}')$ be effective, $\lVert s \rVert_{\sup} \le 1$, and give
$X(\mathbb{C})$ the probability measure $d\mu = c_1(\bar{\mathcal{L}})^{n-1} / \deg_{\mathcal{L}_\mathbb{C}}(X_\mathbb{C})$
induced by $\bar{\mathcal{L}}$. On $\Gamma(\mathcal{E} + N\mathcal{L} - j\mathcal{M})$ consider the
$L^2$ norm $\lVert t \rVert_{L^2} = (\int |t|^2 \, d\mu)^{1/2}$ and the norm $\lVert t \rVert_s =
(\int |s|^2 |t|^2 \, d\mu)^{1/2}$ induced by the injection $t \mapsto s \otimes t$ into
$\Gamma(\mathcal{E} + N\mathcal{L} - j\mathcal{M} + \mathcal{M}')$, with arithmetic Euler
characteristics $\chi_{L^2}$ and $\chi_s$, so that $\chi_{L^2} - \chi_s = \log(\mathrm{vol}(B_{L^2})
/ \mathrm{vol}(B_s))$ for their unit balls. Then, as $N, j \to \infty$,

$$\chi_{L^2}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) - \chi_s(\bar{\mathcal{E}}
+ N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) \ge \operatorname{rank} \Gamma(N\mathcal{L}) \Bigl(\int
\log |s(z)| \, d\mu\Bigr) \Bigl(1 + O\Bigl(\frac{1}{j} + \frac{1}{N}\Bigr)\Bigr).$$

## Proof

Yuan follows Abbes and Bouche. Take a real basis $t_1, \dots, t_r$ of $\Gamma(\mathcal{E} +
N\mathcal{L} - j\mathcal{M})_\mathbb{R}$ orthonormal for $\lVert \cdot \rVert_{L^2}$ and orthogonal
for $\lVert \cdot \rVert_s$. Then $\log(\mathrm{vol}(B_{L^2}) / \mathrm{vol}(B_s))$ is $\sum_k \log
\lVert t_k \rVert_s = \frac12 \sum_k \log \int |s|^2 |t_k|^2 \, d\mu$. Each $|t_k|^2 \, d\mu$ is a
probability measure, so Jensen's inequality for $\log$ bounds this below by $\frac12 \int \log
|s|^2 \cdot \sum_k |t_k|^2 \, d\mu$. Since $\log |s| \le 0$, the
[distortion bound](distortion-bound-for-a-twisted-difference-of-positive-line-bundles.md) for
$\sum_k |t_k|^2 = b(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}})$ gives the lower
bound $\dim \Gamma(\mathcal{E} + N\mathcal{L}) \int \log |s| \, d\mu \, (1 + O(1/j + 1/N))$, which
Yuan writes as the bound stated.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arithmetic-intersection-theory/arithmetic-variety.md), for arithmetic
  Euler characteristics of normed lattices of sections
- [Positivity of hermitian line bundles](../../positivity-of-hermitian-line-bundles.md), for
  positive curvature at infinity

## Proof depends on

- [Distortion bound for a twisted difference of positive line bundles](distortion-bound-for-a-twisted-difference-of-positive-line-bundles.md)

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: §2.4, pp. 20–21;
  Theorem 2.10, p. 21, with its proof, p. 23. The arXiv version was read; it was not compared with
  the published text.
