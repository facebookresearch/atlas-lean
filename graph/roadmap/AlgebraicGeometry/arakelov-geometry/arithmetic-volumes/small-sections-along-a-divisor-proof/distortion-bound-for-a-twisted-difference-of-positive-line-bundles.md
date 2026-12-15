# Distortion bound for a twisted difference of positive line bundles

Let $X$ be a compact complex manifold, every connected component of the same dimension, with the
[distortion functions](asymptotics-of-distortion-functions.md) $b$ of hermitian line bundles taken
for a probability measure $d\mu$. If $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ have positive
curvature and $d\mu$ is the probability measure induced by $\bar{\mathcal{L}}$, then for every
hermitian line bundle $\bar{\mathcal{E}}$

$$b(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}})(z) \le \dim \Gamma(\mathcal{E} +
N\mathcal{L}) \Bigl(1 + O\Bigl(\frac{1}{N} + \frac{1}{j}\Bigr)\Bigr)$$

uniformly on $X$ as $N, j \to \infty$.

## Proof

Take $\bar{\mathcal{E}}$ trivial. Fix $z \in X$ and choose an orthonormal basis of $\Gamma(j\mathcal{M})$,
for the measure induced by $\bar{\mathcal{M}}$, with only one member $s^j$ nonzero at $z$. The
asymptotics of distortion functions for $j\bar{\mathcal{M}}$ give $|s^j(z)|^2 = \dim \Gamma(j\mathcal{M})
(1 + O(1/j))$ and the same bound for $\lVert s^j \rVert_{\sup}^2$, so $|s^j(z)| / \lVert s^j
\rVert_{\sup} = 1 + O(1/j)$, whatever the measure. Now use the measure of $\bar{\mathcal{L}}$. Take
a basis $t_1, \dots, t_r$ of $\Gamma(N\mathcal{L} - j\mathcal{M})$ orthonormal for the $L^2$ norm and
orthogonal for the norm $\lVert s^j t \rVert_{L^2}$. The sections $s^j t_k$ are orthogonal in
$\Gamma(N\mathcal{L})$; normalizing them and applying the asymptotics for $N\bar{\mathcal{L}}$
bounds $\sum_k |s^j(z) t_k(z)|^2 / \lVert s^j t_k \rVert_{L^2}^2$ by $\dim \Gamma(N\mathcal{L})(1 +
O(1/N))$. Since $\lVert s^j t_k \rVert_{L^2}^2 \le \lVert s^j \rVert_{\sup}^2 = |s^j(z)|^2 (1 +
O(1/j))$, this gives $\sum_k |t_k(z)|^2 \le \dim \Gamma(N\mathcal{L}) (1 + O(1/N + 1/j))$, which is
the claim.

## Remarks

Moriwaki's [effective distortion estimate](effective-distortion-estimate-for-a-difference-of-positive-line-bundles.md)
treats the case without a twist $\bar{\mathcal{E}}$, with explicit constants valid for all $a \ge
1$ and $b \ge 3C_2$; this page allows a twist but is only asymptotic. Yuan remarks that, since every
hermitian line bundle is a difference of two ample ones with positive curvature, the estimate
bounds $b(N\bar{\mathcal{L}})$ for every hermitian line bundle $\bar{\mathcal{L}}$.

## Depends on

- [Asymptotics of distortion functions](asymptotics-of-distortion-functions.md), for distortion
  functions

## Proof depends on

- [Asymptotics of distortion functions](asymptotics-of-distortion-functions.md)

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: Proposition 2.12 with its
  proof and the Remark after it, p. 22. The arXiv version was read; it was not compared with the
  published text.
