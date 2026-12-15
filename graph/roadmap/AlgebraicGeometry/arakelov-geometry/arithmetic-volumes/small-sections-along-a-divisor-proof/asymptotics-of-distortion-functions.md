# Asymptotics of distortion functions

Let $X$ be a compact complex manifold of complex dimension $m$, not necessarily connected but with
every connected component of dimension $m$, and $d\mu$ a probability measure on $X$. For a hermitian
line bundle $\bar{\mathcal{L}}$ on $X$, the $L^2$ norm for $d\mu$ makes $\Gamma(\mathcal{L})$ a
Hilbert space; the *distortion function* of $\bar{\mathcal{L}}$ is

$$b(\bar{\mathcal{L}})(z) = |s_1(z)|^2 + \dots + |s_r(z)|^2$$

for an orthonormal basis $s_1, \dots, s_r$ of $\Gamma(\mathcal{L})$, which does not depend on the
basis, and $b(\bar{\mathcal{L}}) = 0$ when $\Gamma(\mathcal{L}) = 0$.

If $\bar{\mathcal{L}}$ has positive curvature and $d\mu$ is the probability measure induced by
$\bar{\mathcal{L}}$ (proportional to $c_1(\bar{\mathcal{L}})^m$), then for every hermitian line
bundle $\bar{\mathcal{E}}$

$$b(\bar{\mathcal{E}} + N\bar{\mathcal{L}})(z) = \dim \Gamma(\mathcal{E} + N\mathcal{L}) \Bigl(1 +
O\Bigl(\frac{1}{N}\Bigr)\Bigr)$$

uniformly on $X$ as $N \to \infty$.

## Proof

Not given here: Yuan states the theorem as proved independently by Bouche and by Tian, and gives no
proof; neither of their papers was read for this page.

## Expansion

A page for the proof of Bouche and Tian, from their papers, is needed before this statement is
ready.

## Depends on

- [Positivity of hermitian line bundles](../../positivity-of-hermitian-line-bundles.md), for
  positive curvature

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: §2.4.1 and Theorem 2.11,
  p. 21, as cited in Yuan, who credits it to Bouche and to Tian. The arXiv version was read; it was
  not compared with the published text.
