# Near-optimal multilinear Kakeya inequality

Let $d\geq2$, let $0<\delta\leq1$, and let $\mathbb T_1,\ldots,\mathbb T_d$ be finite [transversal](multilinear-kakeya-scale-loss.md) families of [$\delta$-tubes](multilinear-kakeya-scale-loss.md).

For each $d/(d-1)<q\leq\infty$, there exists $C>0$, independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{q/d}(\mathbb R^d)}
\leq C\prod_{j=1}^d\left(\delta^{d/q}\#\mathbb T_j\right),
$$

Furthermore, for each $\varepsilon>0$, there exists $C>0$, similarly independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{1/(d-1)}(B(0,1))}
\leq C\delta^{-\varepsilon}
\prod_{j=1}^d\left(\delta^{d-1}\#\mathbb T_j\right).
$$

Here $B(0,1)$ is the Euclidean unit ball and both norms are [$L^p$ norms](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure. At $q=\infty$, $q/d=\infty$ and $d/q=0$. The statements include empty tube families, with empty sums equal to zero.

## Depends on

- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)

## Proof depends on

- [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md)
- [Determinant bound for perturbed Gaussian mixtures](perturbed-gaussian-determinant-bound.md)

## Expansion

- Prove that the local endpoint estimate on $B(0,1)$ with loss $\delta^{-\varepsilon}$ for every $\varepsilon>0$ is equivalent to $K^*(1\times\cdots\times1\to\frac{d}{d-1};\varepsilon)$ for every $\varepsilon>0$ (Bennett–Carbery–Tao, Section 2, stated without proof).

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Theorem 1.15; Section 4, opening description of the perturbed Loomis–Whitney route; Section 2, paragraph identifying Theorem 1.15 with $K^*$ estimates. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
