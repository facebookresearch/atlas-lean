# Global upper and lower bounds for the volume-scaled residual estimator

On conforming bisection refinements, the residual estimator with mesh size $|T|^{1/d}$ bounds the energy error from above, and it is bounded by the energy error plus the oscillation of the right-hand side; it also dominates that oscillation.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), there are constants $C_1, C_2 > 0$, depending only on $\mathcal{T}_0$ and the polynomial degree $r$, such that every $\mathcal{T} \in \mathbb{T}$ with Galerkin solution $U = U_{\mathcal{T}}$ satisfies:

1. (**Upper bound**)

    $$
    \|\nabla(u - U)\|_{L^2(\Omega)}^2 \le C_1 \, \eta_{\mathcal{T}}(U, \mathcal{T})^2 ;
    $$

2. (**Lower bound**)

    $$
    C_2 \, \eta_{\mathcal{T}}(U, \mathcal{T})^2 \le \|\nabla(u - U)\|_{L^2(\Omega)}^2 + \operatorname{osc}_{\mathcal{T}}(f)^2 .
    $$

Moreover, every $V \in \mathbb{V}(\mathcal{T})$ and $T \in \mathcal{T}$ satisfy $h_T \|f - \Pi_T f\|_{L^2(T)} \le \eta_{\mathcal{T}}(V, T)$, so $\operatorname{osc}_{\mathcal{T}}(f) \le \eta_{\mathcal{T}}(V, \mathcal{T})$. Both quantities are monotone under refinement: if $\mathcal{T}, \mathcal{T}_* \in \mathbb{T}$ with $\mathcal{T} \le \mathcal{T}_*$, then $\operatorname{osc}_{\mathcal{T}_*}(f) \le \operatorname{osc}_{\mathcal{T}}(f)$ and $\eta_{\mathcal{T}_*}(V, \mathcal{T}_*) \le \eta_{\mathcal{T}}(V, \mathcal{T})$ for every $V \in \mathbb{V}(\mathcal{T})$.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Proof depends on

- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)
- [Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)
- [Inverse inequalities on shape-regular finite-element meshes](../lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)

## Remarks

The source's claims beyond the statement above. The source states the two bounds as well known and quotes them from the a posteriori error literature (Lemma 2.2), with the constant of the upper bound depending on $\mathcal{T}_0$ and the inverse of the coercivity constant, and that of the lower bound on $\mathcal{T}_0$ and the continuity constant of the bilinear form. The domination of the oscillation by the indicator and the monotonicity under refinement are its Remark 2.1, which also notes that the indicator and the oscillation of an element do not change when the element is kept in a refinement.

Other pages state related results: [Global reliability and local efficiency of the residual a posteriori estimator](global-reliability-and-local-efficiency-of-residual-estimator.md) states an upper bound and a local lower bound for $d \in \{2, 3\}$, with face-weighted jump terms and the oscillation taken with respect to polynomials of degree $r - 1$.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §2.4, Remark 2.1 and Lemma 2.2, inequalities (2.6) and (2.7), with $A = I$ and $c = 0$; for the oscillation of $f$ alone, §5.1.
- M. Ainsworth and J. T. Oden, *A Posteriori Error Estimation in Finite Element Analysis*, Wiley, 2000, cited by Cascon, Kreuzer, Nochetto and Siebert for the bounds of Lemma 2.2 (not read; unverified).
- R. Verfürth, *A Review of A Posteriori Error Estimation and Adaptive Mesh-Refinement Techniques*, Wiley–Teubner, 1996, cited by Cascon, Kreuzer, Nochetto and Siebert for the bounds of Lemma 2.2 (not read; unverified).
