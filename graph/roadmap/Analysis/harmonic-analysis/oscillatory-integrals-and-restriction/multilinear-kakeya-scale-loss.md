# Multilinear Kakeya estimates with scale loss

Let $d\geq2$, $\alpha\geq0$ and $d/(d-1)\leq q\leq\infty$. For $0<\delta\leq1$, a $\delta$-tube is a rectangular box in $\mathbb R^d$ with $d-1$ sides of length $\delta$ and one side of length $1$; its long-side direction is the direction of the side of length $1$. Let $\mathbb T_1,\ldots,\mathbb T_d$ be finite families of $\delta$-tubes. Write $\#\mathbb T_j$ for the number of tubes in the family, and $\chi_T$ for the indicator of a tube $T$.

The families are transversal if the long-side directions of the tubes in $\mathbb T_j$ lie in a sufficiently small fixed neighborhood of the standard basis vector $e_j$ in the unit sphere $\mathbb S^{d-1}\subset\mathbb R^d$; a family may contain parallel tubes.

The notation

$$
K^*(1\times\cdots\times1\to q;\alpha)
$$

means that there exists $C>0$, depending only on $\alpha,d,q$, such that for every such transversal collection and every $0<\delta\leq1$,

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{q/d}(\mathbb R^d)}
\leq C\delta^{-\alpha}\prod_{j=1}^d\left(\delta^{d/q}\#\mathbb T_j\right).
$$

The norm is the [$L^{q/d}$ norm](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure. For $q=\infty$, $q/d=\infty$ and $d/q=0$. Empty families are allowed, with an empty sum equal to zero.

## Depends on

None.

## Expansion

- Define the neighborhoods of $e_1,\ldots,e_d$ in $\mathbb S^{d-1}$ that contain the long-side directions of the tubes in $\mathbb T_1,\ldots,\mathbb T_d$ (Bennett–Carbery–Tao, Section 1).

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 1, paragraph preceding the multilinear Kakeya conjecture; Section 2, opening definition of $K^*$. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
