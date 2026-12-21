# $L^2$ norms under restriction to a submanifold

Let $M$ be a compact complex manifold of dimension $n$, $\bar H_1, \dots, \bar H_l$ holomorphic line
bundles on $M$ with smooth hermitian metrics, $V$ a closed complex submanifold of $M$, and
$\Omega_M$, $\Omega_V$ volume forms on $M$ and $V$. There is a constant $C$ such that

$$C (m_1 + \dots + m_l + 1)^{2n} \int_M |s|^2 \, \Omega_M \ge \int_V |s|_V|^2 \, \Omega_V$$

for all integers $m_1, \dots, m_l \ge 0$ and all $s \in H^0(M, m_1 H_1 + \dots + m_l H_l)$, the
pointwise norm being that of the tensor product metric.

## Proof

The sup norm of $s$ bounds that of its restriction $s|_V$, which bounds $\int_V |s|_V|^2 \,
\Omega_V / \int_V \Omega_V$. [Gromov's inequality](../../gromov-inequality.md) with $p = 2$ bounds
$\lVert s \rVert_{\sup}^2$ by a constant times $(m_1 + \dots + m_l + 1)^{2n} \int_M |s|^2 \,
\Omega_M$.

## Depends on

- [Hermitian holomorphic line bundles in local frames](../../hermitian-lines.md), for hermitian
  line bundles and their tensor product metrics

## Proof depends on

- [Gromov's inequality](../../gromov-inequality.md)

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: Corollary 1.1.3
  with its proof, p. 8. The arXiv version was read; it was not compared with the published text.
