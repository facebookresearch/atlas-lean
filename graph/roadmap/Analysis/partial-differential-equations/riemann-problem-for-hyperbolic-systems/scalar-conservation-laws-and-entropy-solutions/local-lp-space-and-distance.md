# Local $L^p$ space and its distance on an open set

Fix an integer $n\ge 1$, an open set $\Omega\subseteq\mathbb R^n$ and $1\le p<\infty$. The space $L^p_{\mathrm{loc}}(\Omega)$ consists of Lebesgue measurable real functions on $\Omega$, identified up to equality almost everywhere, for which

$$
\|f\|_{p,K}=\left(\int_K |f(x)|^p\,dx\right)^{1/p}<\infty
$$

for every compact $K\subseteq\Omega$. Local $L^p$ convergence means convergence in each of these seminorms.

For each integer $j\ge 1$ put

$$
K_j=\{x\in\Omega: |x|\le j,\ |x-z|\ge 1/j\text{ for every } z\in\mathbb R^n\setminus\Omega\},
$$

using Euclidean length. The condition on $z$ is vacuous for $\Omega=\mathbb R^n$. Define the distance by

$$
d_p(f,g)=\sum_{j=1}^{\infty}\min\{2^{-j},\|f-g\|_{p,K_j}\}.
$$

The function $d_p$ is a metric on $L^p_{\mathrm{loc}}(\Omega)$, and convergence in $d_p$ is exactly local $L^p$ convergence.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Convergence of the geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the summable caps in the distance formula.

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2#page=5), *Expositiones Mathematicae* 28 (2010), 385–394. Version read: arXiv:0906.4883v2, §3, p. 5, paragraph immediately preceding Corollary 8.
