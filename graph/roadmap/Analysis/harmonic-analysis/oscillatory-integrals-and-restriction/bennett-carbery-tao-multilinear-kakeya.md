# Near-optimal multilinear Kakeya inequality

Let $d\geq2$, let $0<\delta\leq1$, and let $\mathbb T_1,\ldots,\mathbb T_d$ be finite transversal families of $\delta$-tubes with the directional condition and notation in [multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md).

For each $d/(d-1)<q\leq\infty$, there exists $C>0$, independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{q/d}(\mathbb R^d)}
\leq C\prod_{j=1}^d\left(\delta^{d/q}\#\mathbb T_j\right).
$$

Furthermore, for each $\varepsilon>0$, there exists $C>0$, similarly independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{1/(d-1)}(B(0,1))}
\leq C\delta^{-\varepsilon}
\prod_{j=1}^d\left(\delta^{d-1}\#\mathbb T_j\right).
$$

Here $B(0,1)$ is the Euclidean unit ball and both norms use Lebesgue measure. At $q=\infty$, $q/d=\infty$ and $d/q=0$. The statements include empty tube families, with empty sums equal to zero.

## Depends on

- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)

## Proof depends on

- [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md)
- [Determinant bound for perturbed Gaussian mixtures](perturbed-gaussian-determinant-bound.md)
- [Loomis–Whitney and Brascamp–Lieb inequalities](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/README.md)
- The source's Section 4 specialization from perturbed Gaussian mixtures to transversal tube families.

## Expansion

Quantify the direction neighborhoods on the scale-loss definition page. State the Section 4 specialization and the steps proving both conclusions of Theorem 1.15, including the endpoint loss. Resolve the open Gaussian-mixture proof dependencies. Section 2 also identifies the local endpoint conclusion with the global $K^*$ formulation; state the steps supporting that identification before using it in restriction bootstrapping.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Theorem 1.15; Section 4, opening description of the perturbed Loomis–Whitney route; Section 2, paragraph identifying Theorem 1.15 with $K^*$ estimates. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
