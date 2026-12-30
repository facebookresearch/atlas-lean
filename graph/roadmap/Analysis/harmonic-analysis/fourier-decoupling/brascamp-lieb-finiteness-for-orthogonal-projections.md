# Finiteness of the Brascamp–Lieb constant for orthogonal projections

Let $n\ge2$, $1\le k\le n-1$ and $m\ge1$ be integers, and for $j=1,\ldots,m$ let $\pi_j\colon\mathbb R^n\to V_j$ be the orthogonal projection onto a linear subspace $V_j\subseteq\mathbb R^n$ of dimension $k$, with the Lebesgue measure of $V_j$ given by the inner product. Let

$$
\mathrm{BL}=\sup\frac{\Big\|\big(\prod_{j=1}^m|g_j\circ\pi_j|\big)^{1/m}\Big\|_{L^{2n/k}(\mathbb R^n)}}{\big(\prod_{j=1}^m\|g_j\|_{L^2(V_j)}\big)^{1/m}}\in[0,\infty],
$$

the supremum over all measurable $g_j\colon V_j\to\mathbb C$ with $0<\|g_j\|_{L^2(V_j)}<\infty$. Then $\mathrm{BL}<\infty$ if and only if

$$
\dim V\le\frac{n}{km}\sum_{j=1}^m\dim\pi_j(V)
$$

for every linear subspace $V\subseteq\mathbb R^n$.

Equivalently: for $V=\mathbb R^n$ both sides are $n$, and with $f_j=|g_j|^2$ and the exponents $p_j=\frac n{km}$ this is the case of orthogonal projections onto subspaces of one dimension $k$ of the Brascamp–Lieb inequality $\int_{\mathbb R^n}\prod_jf_j(\pi_jx)^{p_j}\,dx\le C\prod_j\big(\int_{V_j}f_j\big)^{p_j}$.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md), for the projections $\pi_j$ and their images
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for the norms in $L^2(V_j)$ and $L^{2n/k}(\mathbb R^n)$
- [A basis parallelepiped has unit mass](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/normalizing-volume-by-a-basis/a-basis-parallelepiped-has-unit-mass.md), for the Lebesgue measure of $V_j$ normalized by an orthonormal basis

## Proof depends on

This node has no prerequisites.

## Expansion

First compare the statement with the cited theorem. A good expansion states the characterization of the finite Brascamp–Lieb constants for general linear surjections and exponents, after finding its place in J. Bennett, A. Carbery, M. Christ and T. Tao, *The Brascamp–Lieb inequalities: finiteness, structure and extremals*, Geom. Funct. Anal. 17 (2008), 1343–1415, and derives the statement above from it. If that characterization is used in a form that assumes the exponents to be at most $1$, the derivation also needs $\frac n{km}\le1$; as taking $V=\ker\pi_j$ in the condition shows.

## Related topics

- [Multiscale iteration for moment-curve decoupling](moment-curve-multiscale-iteration.md), whose proof uses this criterion

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, §6, Theorem 6.1, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
