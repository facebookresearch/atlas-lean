# Local Gromov inequality

Let $a > b > c > 0$ be real numbers, and let $U$, $V$ and $W$ be the balls of radii $a$, $b$ and $c$
about the origin of $\mathbb{C}^n$ for the euclidean norm $|z| = (|z_1|^2 + \dots +
|z_n|^2)^{1/2}$. Let $\Omega$ be a volume form on $U$, let $\bar H_1, \dots, \bar H_l$ be holomorphic
line bundles on $U$ with smooth hermitian metrics, and for each $i$ let $\omega_i$ be a holomorphic
section of $H_i$ that vanishes nowhere on $U$; write $|\cdot|_{(m_1, \dots, m_l)}$ for the norm of
the tensor product metric on $m_1 H_1 + \dots + m_l H_l$. There is a constant $C$, depending only on
$\bar H_1, \dots, \bar H_l$, $\omega_1, \dots, \omega_l$, $\Omega$, $a$, $b$, $c$ and $n$, such that

$$\sup_{x \in W} |s|^p_{(m_1, \dots, m_l)}(x) \le C \lceil p \rceil^{2n} (m_1 + \dots + m_l + 1)^{2n}
\int_V |s|^p_{(m_1, \dots, m_l)} \, \Omega$$

for every real number $p > 0$, all integers $m_1, \dots, m_l \ge 0$ and all $s \in H^0(U, m_1 H_1 +
\dots + m_l H_l)$, where $\lceil p \rceil$ is the least integer that is at least $p$.

## Proof

Write $u_i = |\omega_i|$ and $s = f \omega_1^{m_1} \cdots \omega_l^{m_l}$ with $f$ holomorphic on
$U$, and let $|z|' = |z_1| + \dots + |z_n|$. A bound for the derivatives of the $u_i$ on $V$ gives
$D \ge 1/(b - c)$ with $u_i(x) \ge u_i(x_0)(1 - D|x - x_0|')$ for all $x_0$ in the closure of $W$
and all $x$ with $|x - x_0|' \le 1/D$; these $x$ form a set $B(x_0)$ in the closed ball of radius
$b$. Take $x_0$ in the closure of $W$ where $|s|_{(m_1, \dots, m_l)}$ is largest, a constant $e > 0$
with $\Omega \ge e \, \Omega_{\mathrm{can}}$ on $V$ for the euclidean volume form
$\Omega_{\mathrm{can}}$, and $m = p(m_1 + \dots + m_l)$. Then $\int_V |s|^p_{(m_1, \dots, m_l)} \,
\Omega$ is at least $e \, u_1(x_0)^{pm_1} \cdots u_l(x_0)^{pm_l}$ times the integral of $|f|^p (1 -
D|x - x_0|')^m \, \Omega_{\mathrm{can}}$ over $B(x_0)$. In polar coordinates about $x_0$ in each
variable, the sub-mean-value inequality for $|f|^p$ on circles bounds the integral over each torus
below by $(2\pi)^n |f(x_0)|^p$, and an elementary lower bound for the remaining integral over the
radii (Moriwaki's Claim 1.1.1.1) gives $\int_V |s|^p_{(m_1, \dots, m_l)} \, \Omega \ge C'
|s(x_0)|^p_{(m_1, \dots, m_l)} / ((\lceil m \rceil + 1)^n (\lceil m \rceil + 2)^n)$ with $C' = e
(2\pi)^n / (nD)^{2n}$. Since $\lceil m \rceil \le \lceil p \rceil (m_1 + \dots + m_l)$, the
denominator is at most $2^n \lceil p \rceil^{2n} (m_1 + \dots + m_l + 1)^{2n}$.

## Depends on

- [Hermitian holomorphic line bundles in local frames](../../hermitian-lines.md), for hermitian
  line bundles, frames and their tensor product metrics

## Proof depends on

- [Sub-mean-value inequality for the positive logarithm of a holomorphic function](../../../../../Analysis/complex-analysis/several-complex-variables/hartogs-theorem-on-separate-analyticity/hartogs-pos-log-norm-le-circle-average.md),
  applied to $f / \delta$, for the sub-mean-value inequality of $|f|^p$ on circles, through
  Jensen's inequality and $\delta \to 0$

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: Conventions and
  terminology 1–2, p. 4; §1.1 and Lemma 1.1.1, p. 5, with its proof and Claim 1.1.1.1, pp. 5–7. The
  arXiv version was read; it was not compared with the published text.
