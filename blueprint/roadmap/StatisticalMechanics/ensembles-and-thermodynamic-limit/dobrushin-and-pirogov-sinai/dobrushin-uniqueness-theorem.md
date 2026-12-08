# Dobrushin's uniqueness theorem for Gibbs specifications

If a lattice Gibbs specification $\gamma$ satisfies Dobrushin's condition $\alpha(\gamma) < 1$, then $\gamma$ admits at most one infinite-volume Gibbs measure, and any two measures are compared by the Neumann series $(I - C(\gamma))^{-1}$.

Let $\gamma = (\gamma_\Lambda)_{\Lambda \Subset \mathbb{Z}^d}$ be a Gibbs specification on $\Omega = E^{\mathbb{Z}^d}$ (with $E$ standard Borel) having Dobrushin interdependence matrix $C = C(\gamma)$ and contraction constant $\alpha(\gamma) = \sup_i \sum_j C_{ij} < 1$. For measurable $f : \Omega \to \mathbb{R}$, let $\delta_i(f)$ be its oscillation at site $i$,

$$
\delta_i(f) = \sup\big\{|f(\omega) - f(\eta)| : \omega_k = \eta_k \text{ for all } k \neq i\big\},
$$

and define the seminorm $\||f\|| = \sum_{i \in \mathbb{Z}^d} \delta_i(f)$.

**Theorem (Dobrushin, 1968).**

1. (Comparison inequality.) Define the nonnegative matrix $D = \sum_{n=0}^{\infty} C^n$ (which has finite row sums bounded by $(1 - \alpha(\gamma))^{-1}$). For any two probability measures $\mu, \nu$ on $(\Omega, \mathcal{F})$ such that $\mu \in \mathcal{G}(\gamma)$, and every bounded local function $f$ (one depending on finitely many coordinates),

$$
\Big|\int f\,d\mu - \int f\,d\nu\Big| \le \sum_{i, j \in \mathbb{Z}^d} \delta_i(f)\, D_{ij}\, b_j(\nu),
$$

where $b_j(\nu) \ge 0$ is the single-site discrepancy defined as the smallest constant satisfying

$$
\Big|\int g\, d\nu - \int g\, d(\nu \gamma_{\{j\}})\Big| \le b_j(\nu)\, \delta_j(g)
$$

for every bounded measurable $g : \Omega \to \mathbb{R}$ (in particular, if $\nu \in \mathcal{G}(\tilde{\gamma})$ for a second specification $\tilde{\gamma}$, then $b_j(\nu)$ is at most the supremum over $\omega$ of the total-variation distance between $\gamma_{\{j\}}(\cdot|\omega)$ and $\tilde{\gamma}_{\{j\}}(\cdot|\omega)$).

2. (Uniqueness of the Gibbs state.) If both $\mu, \nu \in \mathcal{G}(\gamma)$, then $\nu \gamma_{\{j\}} = \nu$ forces $b_j(\nu) = 0$ for every $j \in \mathbb{Z}^d$, so $\int f\,d\mu = \int f\,d\nu$ for all local bounded functions $f$, and therefore $\mu = \nu$. Hence $|\mathcal{G}(\gamma)| \le 1$.

3. (High-temperature uniqueness corollary.) For any uniformly absolutely summable potential $\Phi$, whenever $0 < \beta < \beta_0$, where

$$
\beta_0 = \frac{2}{\sup_i \sum_{A \ni i} (|A| - 1)\operatorname{osc}(\Phi_A)}
$$

(with $\beta_0 = +\infty$ if the denominator is $0$), Dobrushin's condition $\alpha(\gamma) < 1$ holds and $|\mathcal{G}(\gamma)| \le 1$; when $E$ is compact and the specification is quasilocal (Feller), compactness yields existence and hence $|\mathcal{G}(\gamma)| = 1$.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): Gibbs specification $\gamma$ and DLR Gibbs measure set $\mathcal{G}(\gamma)$
- [Dobrushin interdependence matrix and contraction constant](dobrushin-interdependence-matrix.md): Dobrushin interdependence matrix $C(\gamma)$ and condition $\alpha(\gamma) < 1$

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): single-site DLR invariance $\mu \gamma_{\{i\}} = \mu$
- [Dobrushin interdependence matrix and contraction constant](dobrushin-interdependence-matrix.md): coupling bound on single-site total-variation distances $C_{ij}(\gamma)$

## Sources

- R. L. Dobrushin, "The description of a random field by means of conditional probabilities and conditions of its regularity", *Theory of Probability and Its Applications* 13 (1968), 197–224, Theorem 3, [doi:10.1137/1113026](https://doi.org/10.1137/1113026).
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., De Gruyter, 2011, Theorem 8.7 and Proposition 8.8, [doi:10.1515/9783110250329](https://doi.org/10.1515/9783110250329).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Theorem 6.31, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
