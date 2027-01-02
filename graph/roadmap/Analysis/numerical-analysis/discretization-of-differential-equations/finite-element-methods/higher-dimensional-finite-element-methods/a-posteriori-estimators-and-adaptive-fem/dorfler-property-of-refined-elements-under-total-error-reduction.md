# Dörfler property of the refined elements under total-error reduction

If a refinement reduces the total error (energy error plus oscillation) by a sufficiently small factor, then the elements it refines satisfy Dörfler's marking criterion for every marking parameter below a fixed threshold.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), let $C_1$ be a constant as in [Localized upper bound for nested Galerkin solutions](localized-upper-bound-for-nested-galerkin-solutions.md) (valid for the global upper bound and the localized upper bound), let $C_2$ be a constant of the lower bound in [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md), and set

$$
\theta_* := \Bigl( \frac{C_2}{1 + C_1} \Bigr)^{1/2} .
$$

Let $\theta \in (0, \theta_*)$ and $\mu := \frac{1}{2} \bigl( 1 - \theta^2 / \theta_*^2 \bigr) \in (0, \tfrac{1}{2})$. Let $\mathcal{T}, \mathcal{T}_* \in \mathbb{T}$ with $\mathcal{T} \le \mathcal{T}_*$, with Galerkin solutions $U := U_{\mathcal{T}}$ and $U_* := U_{\mathcal{T}_*}$, be such that

$$
\|\nabla(u - U_*)\|_{L^2(\Omega)}^2 + \operatorname{osc}_{\mathcal{T}_*}(f)^2 \le \mu \bigl( \|\nabla(u - U)\|_{L^2(\Omega)}^2 + \operatorname{osc}_{\mathcal{T}}(f)^2 \bigr).
$$

Then the set $\mathcal{R} := \mathcal{R}_{\mathcal{T} \to \mathcal{T}_*}$ of refined elements satisfies Dörfler's property

$$
\eta_{\mathcal{T}}(U, \mathcal{R}) \ge \theta \, \eta_{\mathcal{T}}(U, \mathcal{T}) .
$$

If $\eta_{\mathcal{T}}(U, \mathcal{T}) = 0$, the conclusion holds for every $\mathcal{R}$, the empty set included.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)
- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)
- [Localized upper bound for nested Galerkin solutions](localized-upper-bound-for-nested-galerkin-solutions.md)

## Proof depends on

- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)
- [Localized upper bound for nested Galerkin solutions](localized-upper-bound-for-nested-galerkin-solutions.md)
- [Pythagoras identity for nested Galerkin solutions](pythagoras-identity-for-nested-galerkin-solutions.md)

## Remarks

The source's claims beyond the statement above. For the general operator $-\operatorname{div}(A \nabla u) + c u$ the threshold is $\theta_*^2 = C_2 / \bigl(1 + C_1 (1 + 2 \Lambda_1 \operatorname{osc}_{\mathcal{T}_0}(D, \mathcal{T}_0)^2)\bigr)$, where $\operatorname{osc}_{\mathcal{T}_0}(D, \mathcal{T}_0)$ measures the oscillation of the coefficients on $\mathcal{T}_0$ (Assumption 5.8(a); the coefficient oscillation is defined in §3.1). The source notes that the threshold depends on the ratio $\sqrt{C_2 / C_1} \le 1$, which measures the quality of the estimator, and that the lemma links Dörfler marking with reduction of the total error.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §5.1, Assumption 5.8(a), and §5.2, Lemma 5.9 with its proof, with $A = I$ and $c = 0$.
