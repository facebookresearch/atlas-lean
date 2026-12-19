# Estimator reduction under refinement by bisection

After one refinement step, the squared residual estimator of any discrete function on the new triangulation is at most a fixed fraction of the old estimator on the marked elements plus the old estimator elsewhere, up to a perturbation by the energy distance of the two discrete functions.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), let

$$
\lambda := 1 - 2^{-b/d} \in (0, 1).
$$

There is a constant $\Lambda > 0$, depending only on $\mathcal{T}_0$ and $r$, with the following property. Let $\mathcal{T} \in \mathbb{T}$, $\mathcal{M} \subseteq \mathcal{T}$ and $\mathcal{T}_* := \mathrm{REFINE}(\mathcal{T}, \mathcal{M})$. Then for all $V \in \mathbb{V}(\mathcal{T})$, all $V_* \in \mathbb{V}(\mathcal{T}_*)$ and all $\delta > 0$,

$$
\eta_{\mathcal{T}_*}(V_*, \mathcal{T}_*)^2 \le (1 + \delta) \bigl( \eta_{\mathcal{T}}(V, \mathcal{T})^2 - \lambda \, \eta_{\mathcal{T}}(V, \mathcal{M})^2 \bigr) + (1 + \delta^{-1}) \, \Lambda \, \|\nabla(V_* - V)\|_{L^2(\Omega)}^2 .
$$

For $\mathcal{M} = \emptyset$ the bound still holds, with no reduction term.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Proof depends on

- [Inverse inequalities on shape-regular finite-element meshes](../lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)

## Remarks

The source's claims beyond the statement above. In the source the constant of the last term is $\Lambda_1 \eta_{\mathcal{T}_0}(D, \mathcal{T}_0)^2$, where $\Lambda_1 = (d + 1) \bar\Lambda_1^2 / c_B$ comes from a local perturbation bound for the indicators (Proposition 3.3), $c_B$ is the coercivity constant of the bilinear form and $\eta_{\mathcal{T}_0}(D, \mathcal{T}_0)$ is a weighted maximum norm of the coefficients of the equation. The reduction factor comes from $h_{T'} \le 2^{-b/d} h_T$ for every element $T'$ of $\mathcal{T}_*$ inside a marked element $T$, and from the fact that the normal derivative of a discrete function on $\mathcal{T}$ does not jump across the new interior sides inside an element of $\mathcal{T}$.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §3.1, Proposition 3.3 and Corollary 3.4 with its proof, with $A = I$ and $c = 0$.
