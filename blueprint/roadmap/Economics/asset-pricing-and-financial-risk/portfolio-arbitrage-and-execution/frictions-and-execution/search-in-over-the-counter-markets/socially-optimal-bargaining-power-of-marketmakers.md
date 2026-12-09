# Socially optimal bargaining power of marketmakers

In the setting of the [marketmakers' search intensities](equilibrium-search-intensities-of-marketmakers.md) with nonatomic marketmakers searching at $\rho = \rho_C(z)$, define investor welfare, social welfare and marketmaker welfare as functions of $z$ by

$$w_I(z) = E\int_0^\infty \big(s - \delta\mu_{lo}(t, \rho) - \rho\mu_m(t, \rho)(A(t, \rho) - B(t, \rho))\big)e^{-rt}\,dt,$$

$$w_S(z) = E\int_0^\infty \big(s - \delta\mu_{lo}(t, \rho)\big)e^{-rt}\,dt - \frac{\Gamma(\rho)}{r},$$

$$w_M(z) = E\int_0^\infty \rho\mu_m(t, \rho)(A(t, \rho) - B(t, \rho))e^{-rt}\,dt - \frac{\Gamma(\rho)}{r},$$

where $\rho = \rho_C(z)$, and let $z_I$, $z_S$ and $z_M$ be the marketmaker bargaining powers that maximize $w_I$, $w_S$ and $w_M$, respectively. Then $z_I > 0$, and there is $\bar r > 0$ such that $z_I < z_S \le z_M = 1$ whenever $r < \bar r$.

## Depends on

- [Equilibrium search intensities of marketmakers](equilibrium-search-intensities-of-marketmakers.md)

## Proof depends on

- [Equilibrium search intensities of marketmakers](equilibrium-search-intensities-of-marketmakers.md)

## Proof route

The proof computes the derivative of investor welfare at $z = 0$ from $\rho_C(0) = 0$ and $\rho_C'(0) > 0$, and the derivative of marketmaker welfare in $z$ from the first-order condition. A proof must also establish existence of the maximizers $z_I, z_S$ and the strict inequality $z_I < z_S$.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 7, Theorem 7; Appendix, the proof of Theorem 7.
