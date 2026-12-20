# Dörfler bulk marking and the adaptive finite element loop (AFEM)

An adaptive finite element method iteratively concentrates mesh refinement on regions of largest local error indicator via the four-stage SOLVE–ESTIMATE–MARK–REFINE cycle driven by Dörfler's bulk marking criterion.

Starting from an initial conforming simplicial triangulation $\mathcal{T}_0$ of $\Omega \subset \mathbb{R}^d$ and a bulk-marking parameter $\theta \in (0, 1]$, the standard adaptive finite element loop (AFEM) generates a sequence of conforming nested triangulations $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \dots$ and Galerkin solutions $u_k \in V_{h_k, 0}$ by repeating four modules at each step $k \ge 0$:

1. **SOLVE**: compute the exact Galerkin solution $u_k \in V_{h_k, 0}$ on $\mathcal{T}_k$;
2. **ESTIMATE**: compute the local residual indicators $\{\eta_k(T) : T \in \mathcal{T}_k\}$ and total estimator $\eta_k = (\sum_{T \in \mathcal{T}_k} \eta_k(T)^2)^{1/2}$;
3. **MARK (Dörfler bulk criterion)**: select a subset $\mathcal{M}_k \subseteq \mathcal{T}_k$ (of minimal cardinality for optimality) satisfying

$$
\sum_{T \in \mathcal{M}_k} \eta_k(T)^2 \ge \theta^2 \, \eta_k^2;
$$

4. **REFINE**: refine all elements in $\mathcal{M}_k$ and perform conforming closure (such as newest-vertex bisection) to obtain a conforming shape-regular refinement $\mathcal{T}_{k+1} \ge \mathcal{T}_k$.

## Depends on

- [Residual-based a posteriori error estimator and data oscillation](residual-a-posteriori-error-estimator.md)

## Proof depends on

- [Residual-based a posteriori error estimator and data oscillation](residual-a-posteriori-error-estimator.md)

## Sources

- [W. Dörfler, A convergent adaptive algorithm for Poisson's equation, *SIAM J. Numer. Anal.* 33 (1996), 1106–1124](https://doi.org/10.1137/0733054), Section 4, pp. 1114–1117.
- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), Section 2, pp. 2527–2531.
