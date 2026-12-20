# $L^2$ norms controlled on an open set

Let $X$ be a compact complex manifold of dimension $n$, $\omega$ a positive $(1, 1)$-form on $X$,
and $\bar H_1, \dots, \bar H_l$ holomorphic line bundles on $X$ with smooth hermitian metrics; write
$|\cdot|_{(m_1, \dots, m_l)}$ for the norm of the tensor product metric on $m_1 H_1 + \dots + m_l
H_l$. For an open set $U$ of $X$ that meets every connected component of $X$ there are positive
constants $C$, $C'$ and $D'$ such that

$$\sup_{x \in X} |s|_{(m_1, \dots, m_l)}(x) \le C^{m_1 + \dots + m_l} \sup_{x \in U} |s|_{(m_1,
\dots, m_l)}(x)$$

and

$$\int_X |s|^2_{(m_1, \dots, m_l)} \, \omega^{\wedge n} \le D' \cdot C'^{\,m_1 + \dots + m_l}
\int_U |s|^2_{(m_1, \dots, m_l)} \, \omega^{\wedge n}$$

for all integers $m_1, \dots, m_l \ge 0$ and all $s \in H^0(X, m_1 H_1 + \dots + m_l H_l)$.

## Proof

Moriwaki attributes the lemma and its proof to T. Mochizuki. The compact $X$ has finitely many
connected components and $U$ meets each of them, so it suffices to prove both inequalities on each
component, for the part of $U$ in it, and to take the largest of the constants; so assume $X$
connected. Shrink $U$ to a coordinate ball,
identified with the unit ball of $\mathbb{C}^n$, and let $W$ be the ball of radius $1/2$. With the
Laplacian $\square_\omega$ defined by $-\frac{\sqrt{-1}}{2\pi} \partial \bar\partial g \wedge
\omega^{\wedge(n-1)} = \square_\omega(g) \, \omega^{\wedge n}$, write $c_1(\bar H_i) \wedge
\omega^{\wedge(n-1)} = a_i \, \omega^{\wedge n}$, choose smooth $\varphi_i$ supported in $W$ with the
same integral as $a_i$, and solve $\square_\omega(F_i) = a_i - \varphi_i$. For $f =
|s|^2_{(m_1, \dots, m_l)} \exp(-(m_1 F_1 + \dots + m_l F_l))$, $\log f$ is harmonic for
$\square_\omega$ on $X \setminus (W \cup \operatorname{Supp} \operatorname{div}(s))$ and $f$ vanishes
on $\operatorname{div}(s)$, so by the maximum principle for harmonic functions the maximum of $f$
over $X \setminus W$ is reached on the boundary of $W$ (Moriwaki's Claim 1.1.4.1). Comparing $f$
with $|s|^2_{(m_1, \dots, m_l)}$ through the minima and maxima of the $\exp(-F_i)$ gives the first
inequality, since $W \subset U$. The [local Gromov inequality](local-gromov-inequality.md), with
$e^x \ge 1 + x$, bounds the maximum over $W$ by a constant to the power $m_1 + \dots + m_l$ times
the integral over $U$, which gives the second.

## Depends on

- [Hermitian holomorphic line bundles in local frames](../../hermitian-lines.md), for hermitian
  line bundles and their tensor product metrics

## Proof depends on

- [Local Gromov inequality](local-gromov-inequality.md)

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: Lemma 1.1.4,
  p. 8, with its proof and Claim 1.1.4.1, pp. 8–9; the proof of Claim 3.4.4, p. 21, which applies
  the lemma to an open set meeting every connected component of $X(\mathbb{C})$. The arXiv version
  was read; it was not compared with the published text.
