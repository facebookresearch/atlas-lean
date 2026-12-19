# Localized upper bound for nested Galerkin solutions

The energy distance between the Galerkin solutions on a triangulation and on one of its refinements is bounded by the residual indicators of the refined elements alone.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), the constant $C_1$ of the upper bound in [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md) can be chosen, still depending only on $\mathcal{T}_0$ and $r$, such that in addition the following holds. For all $\mathcal{T}, \mathcal{T}_* \in \mathbb{T}$ with $\mathcal{T} \le \mathcal{T}_*$, with refined set $\mathcal{R} := \mathcal{R}_{\mathcal{T} \to \mathcal{T}_*}$ and Galerkin solutions $U := U_{\mathcal{T}}$ and $U_* := U_{\mathcal{T}_*}$,

$$
\|\nabla(U_* - U)\|_{L^2(\Omega)}^2 \le C_1 \, \eta_{\mathcal{T}}(U, \mathcal{R})^2 .
$$

If no element is refined ($\mathcal{T}_* = \mathcal{T}$), both sides are zero.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)
- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)

## Proof depends on

- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)
- [Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md)

## Remarks

The source's claims beyond the statement above. The bound uses only the indicators of the refined elements, without a layer of neighbouring elements, which the source describes as a slight improvement of a similar bound of Stevenson (2007) (§3.2). The proof applies the Scott–Zhang operator on each connected component of the interior of the union of the refined elements.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §3.2, Lemma 3.6 and its proof, with $A = I$ and $c = 0$.
- R. Stevenson, Optimality of a standard adaptive finite element method, *Found. Comput. Math.* 7 (2007), 245–269 (not read; unverified).
- C. Carstensen, M. Feischl, M. Page, and D. Praetorius, Axioms of adaptivity, *Comput. Math. Appl.* 67 (2014), 1195–1253, <https://doi.org/10.1016/j.camwa.2013.12.003> (not read; unverified); arXiv version [arXiv:1312.1171v1](https://arxiv.org/abs/1312.1171v1), §5.1, Proposition 5.1, p. 28, which records this bound as the discrete reliability (A4) of the residual estimator with $\mathcal{R}(\mathcal{T}, \widehat{\mathcal{T}}) = \mathcal{T} \setminus \widehat{\mathcal{T}}$, citing Lemma 3.6 of Cascon, Kreuzer, Nochetto and Siebert.
