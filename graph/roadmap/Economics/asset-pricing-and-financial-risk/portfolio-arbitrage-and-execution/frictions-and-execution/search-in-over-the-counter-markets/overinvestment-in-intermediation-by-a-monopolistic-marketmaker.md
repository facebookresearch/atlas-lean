# Overinvestment in intermediation by a monopolistic marketmaker

In the setting of the [marketmakers' search intensities](equilibrium-search-intensities-of-marketmakers.md) with $z = 1$, define investor welfare and social welfare by

$$w_I(\rho) = E\int_0^\infty \big(s - \delta\mu_{lo}(t, \rho) - \rho\mu_m(t, \rho)(A(t, \rho) - B(t, \rho))\big)e^{-rt}\,dt,$$

$$w_S(\rho) = E\int_0^\infty \big(s - \delta\mu_{lo}(t, \rho)\big)e^{-rt}\,dt - \frac{\Gamma(\rho)}{r},$$

and let $\rho_S$ be a maximizer of $w_S$. If $\lambda = 0$, then $w_I$ does not depend on $\rho$ and $\rho_M = \rho_S$. If $\lambda > 0$ and $q \in \{0, 1\}$, then $w_I$ decreases in $\rho$ and $\rho_M > \rho_S$.

## Depends on

- [Equilibrium search intensities of marketmakers](equilibrium-search-intensities-of-marketmakers.md)

## Proof depends on

- [Equilibrium search intensities of marketmakers](equilibrium-search-intensities-of-marketmakers.md)

## Proof route

The proof differentiates the ODE for the spread $\varphi = V_h - V_l$ with respect to $\rho$ and then signs the derivatives of the value functions for $q = 1$ and $q = 0$. A proof must establish: the differentiability in $\rho$; that $\partial\varphi/\partial\rho$ is positive in steady state; that $\partial\mu_{lo}/\partial\rho = \partial\mu_{hn}/\partial\rho < 0$, by a comparison argument; and the step from decreasing investor welfare to $\rho_M > \rho_S$.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 7, the welfare functions and Theorem 6; Appendix, the proof of Theorem 6.
