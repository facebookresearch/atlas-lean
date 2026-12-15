# Effective distortion estimate for a difference of positive line bundles

Let $X$ be a projective complex manifold of dimension $n$. For a volume form $\Omega$ on $X$ with
$\int_X \Omega = 1$ and a hermitian line bundle $\bar H$ on $X$, the *distortion function*
$\operatorname{dist}(\bar H, \Omega)(x) = \sum_i h(s_i, s_i)(x)$ is computed from an orthonormal basis
$s_1, \dots, s_N$ of $H^0(X, H)$ for the inner product $\int_X h(s, s') \, \Omega$ (it does not depend
on the basis, and is $0$ when $H^0(X, H) = 0$); $\Omega(\bar A)$ denotes the normalized volume form
associated with a positive hermitian line bundle $\bar A$.

Let $\bar A$ and $\bar B$ be positive smooth hermitian line bundles on $X$, written additively.
There are positive constants $C_1$ and $C_2$ such that

$$\operatorname{dist}(a\bar A - b\bar B, \Omega(\bar A))(x) \le \dim H^0(aA) \Bigl(1 +
\frac{2C_1}{a} + \frac{3C_2}{b}\Bigr)$$

for all $x \in X$, all integers $a \ge 1$ and all integers $b \ge 3C_2$.

## Proof

By the [asymptotics of distortion functions](asymptotics-of-distortion-functions.md) for $\bar A$
and for $\bar B$, after enlarging the constants, $\dim H^0(aA)(1 - C_1/a) \le \operatorname{dist}(a\bar
A, \Omega(\bar A)) \le \dim H^0(aA)(1 + C_1/a)$ for all $a \ge 1$, and the same for $b\bar B$ with
$\Omega(\bar B)$ and $C_2$. Fix $x$ and take the member $s(b)$ of an orthonormal basis of
$H^0(bB)$ that is the only one nonzero at $x$; then $h_{b\bar B}(s(b), s(b))(x) / \lVert s(b)
\rVert_{\sup}^2 \ge (1 - C_2/b)/(1 + C_2/b)$. Take an orthonormal basis $t_1, \dots, t_r$ of
$H^0(aA - bB)$ with the $s(b) t_i$ orthogonal in $H^0(aA)$. The normalized $s(b) t_i$ are part of an
orthonormal basis of $H^0(aA)$, which bounds $\sum_i h_{a\bar A}(s(b)t_i, s(b)t_i)(x) / \lVert s(b)
t_i \rVert^2$ by $\dim H^0(aA)(1 + C_1/a)$, and $\lVert s(b) t_i \rVert^2 \le \lVert s(b)
\rVert_{\sup}^2$. Together, for $b \ge 3C_2$, $\operatorname{dist}(a\bar A - b\bar B, \Omega(\bar
A))(x) \le \dim H^0(aA)(1 + C_1/a)(1 + C_2/b)/(1 - C_2/b)$, and for $b \ge 3C_2$ the quotient
$(1 + C_1/a)(1 + C_2/b)/(1 - C_2/b)$ is at most $1 + 2C_1/a + 3C_2/b$.

## Remarks

Moriwaki presents this as a result of Yuan and reproves it for the reader. Yuan's
[distortion bound](distortion-bound-for-a-twisted-difference-of-positive-line-bundles.md) allows an
extra twist $\bar{\mathcal{E}}$ but is only asymptotic in $N$ and $j$; this page has no twist and
explicit constants valid for all $a \ge 1$ and $b \ge 3C_2$.

## Depends on

- [Positivity of hermitian line bundles](../../positivity-of-hermitian-line-bundles.md), for
  positive hermitian line bundles

## Proof depends on

- [Asymptotics of distortion functions](asymptotics-of-distortion-functions.md)

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: §1.2 and
  Theorem 1.2.1, p. 10, with its proof, pp. 10–11, reproved after Yuan. The arXiv version was read;
  it was not compared with the published text.
