# Multilinear Kakeya estimates with scale loss

Let $d\geq2$ be an integer, let $\alpha\geq0$ be a real number, and let $q$ be a real number with $q\geq d/(d-1)$ or $q=\infty$. For $0<\delta\leq1$, a $\delta$-tube is a closed rectangular box $T$ in $\mathbb R^d$ with $d-1$ sides of length $\delta$ and one side of length $1$, together with a chosen side of length $1$, its long side; the choice matters only for $\delta=1$. Its long-side direction is given by the two unit vectors $\pm v_T$ parallel to the long side. Let $\mathbb T_1,\ldots,\mathbb T_d$ be finite families of $\delta$-tubes. Write $\#\mathbb T_j$ for the number of tubes in the family, and $\chi_T$ for the indicator of a tube $T$.

Let $e_1,\ldots,e_d$ be the standard basis of $\mathbb R^d$ and $|\cdot|$ the Euclidean norm. The families are transversal if

$$
\min\bigl(|v_T-e_j|,\,|v_T+e_j|\bigr)\leq\frac1{2\sqrt d}\qquad\text{for every }T\in\mathbb T_j\text{ and every }j,
$$

that is, if the long-side directions of the tubes in $\mathbb T_j$ lie in the fixed neighborhood of $\pm e_j$ in the unit sphere $\mathbb S^{d-1}$ of radius $1/(2\sqrt d)$; a family may contain parallel tubes. Then for any choice of one tube $T_j$ from each family, the directions $v_{T_1},\ldots,v_{T_d}$ are linearly independent.

The notation

$$
K^*(1\times\cdots\times1\to q;\alpha)
$$

means that there exists $C>0$, depending only on $\alpha,d,q$, such that for every such transversal collection and every $0<\delta\leq1$,

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{q/d}(\mathbb R^d)}
\leq C\delta^{-\alpha}\prod_{j=1}^d\left(\delta^{d/q}\#\mathbb T_j\right).
$$

The norm is the [$L^{q/d}$ norm](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure, a quasi-norm when $q/d<1$, which happens for $d\geq3$ and $q<d$. For $q=\infty$, $q/d=\infty$ and $d/q=0$. Empty families are allowed, with an empty sum equal to zero.

The radius $\frac1{2\sqrt d}$ affects only the constant: for every $0<r\leq\frac1{2\sqrt d}$, the estimate defined in the same way with $r$ in place of $\frac1{2\sqrt d}$ holds, with some constant depending only on $\alpha,d,q,r$, if and only if $K^*(1\times\cdots\times1\to q;\alpha)$ holds. The same is true for the estimates with the norm of $L^{q/d}(B(0,1))$, on the Euclidean unit ball, in place of that of $L^{q/d}(\mathbb R^d)$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Frobenius norm](../../partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md), for the linear independence of the directions and the bound on the inverse matrix
- [Pushforward of Haar measure by an invertible linear map](../modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md), for the change of variables in the comparison of radii

## Expansion

- First compare the definition with the cited places, which ask for the directions to lie in a sufficiently small fixed neighborhood of $e_j$; the radius $1/(2\sqrt d)$ is a choice made here.
- A good expansion gives the comparison of radii a page of its own, with the splitting of the families into subfamilies of nearly parallel tubes and the linear change of variables as steps.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 1, paragraph preceding the multilinear Kakeya conjecture; Section 2, opening definition of $K^*$. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
- The explicit radius and the convention on the long side for $\delta=1$ are chosen here, and the comparison of radii is derived here.
