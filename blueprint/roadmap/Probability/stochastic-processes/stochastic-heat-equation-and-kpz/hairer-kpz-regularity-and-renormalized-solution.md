# Rough-path solution map for the 1D KPZ equation

The Cole–Hopf solution of the KPZ equation on the circle is a continuous function of its initial condition and of a lift of the noise to a rough-path space.

Consider the 1D KPZ equation on the circle with initial condition $h_0 \in C^\beta$ for some $\beta \in (0, \frac{1}{2})$, and let $\mathcal{S}_{\mathrm{CH}}(h_0, \omega)$ denote its Cole–Hopf solution. There exist a Polish space $\mathcal{X}$, a measurable map $\Psi : \Omega \to \mathcal{X}$, a lower semicontinuous map $T_\star : C^\beta \times \mathcal{X} \to (0, \infty]$ and a map $\mathcal{S}_{\mathrm{R}}$ from $C^\beta \times \mathcal{X}$ to continuous paths in $\bar{C}^{1/2 - \beta}$ such that $(t, h_0, \Psi) \mapsto \mathcal{S}_{\mathrm{R}}(h_0, \Psi)(t)$ is continuous on $\{t < T_\star(h_0, \Psi)\}$, and, for every $h_0 \in C^\beta$, almost surely $T_\star(h_0, \Psi(\omega)) = \infty$ and $\mathcal{S}_{\mathrm{CH}}(h_0, \omega) = \mathcal{S}_{\mathrm{R}}(h_0, \Psi(\omega))$.

## Depends on

- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)
- [Mild solutions of the multiplicative SHE with measure initial data and the chaos series from a point](she-with-measure-initial-data-and-chaos-series.md)

## Expansion

Decompose Hairer's intrinsic KPZ theory into four milestones:
1. **Model / tree-indexed stochastic objects:** construct the renormalized rough/model enhancements of the linear stochastic heat solution $\Psi = \partial_t^{-1} \xi$ and its Wick-renormalized nonlinear products up to homogeneity $0$.
2. **Modelled distributions and Schauder reconstruction:** establish Hairer's reconstruction theorem and Schauder estimate for the heat kernel on modelled distributions.
3. **Local fixed-point solution:** solve the lifted abstract KPZ equation via Banach contraction in modelled-distribution space.
4. **Identification with Cole–Hopf:** apply the smooth chain rule to $e^{h_\varepsilon}$ and pass to the $\varepsilon \downarrow 0$ limit to match $\log Z$ and obtain global existence.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, Theorem 1.1, [Annals](https://doi.org/10.4007/annals.2013.178.2.4).
- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, [Springer](https://doi.org/10.1007/s00222-014-0505-4).
