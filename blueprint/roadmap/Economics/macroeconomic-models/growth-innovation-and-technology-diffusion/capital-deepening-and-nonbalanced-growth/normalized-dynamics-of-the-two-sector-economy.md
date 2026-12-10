# Normalized dynamics of the two-sector economy

In the [two-sector economy with different capital intensities](two-sector-economy-with-different-capital-intensities.md), households have
utility

$$\int_0^\infty e^{-(\rho - n)t}\frac{\tilde c(t)^{1-\theta} - 1}{1 - \theta}dt$$

in consumption per capita $\tilde c$, with $n < \rho$ and $\theta > 0$ (the source allows $\theta \ge 0$; the page assumes $\theta > 0$, as the equation for $\dot c/c$ below divides by $\theta$). Let $\Phi(K, t)$ be maximized output in the
static equilibrium, and let $\kappa$, $\lambda$ be the sector-1 shares of capital and labour there. The planner's problem is to maximize this utility subject to
$\dot K = \Phi(K, t) - \delta K - e^{nt}L(0)\tilde c$ with $K(0) > 0$ given.

**Assumption 1.** Sector 1 is more labor intensive (or less capital intensive), that is, $\Delta \equiv \alpha_1 - \alpha_2 > 0$.

**Assumption 2.** Either $m_1/\alpha_1 < m_2/\alpha_2$ and $\varepsilon < 1$, or $m_1/\alpha_1 > m_2/\alpha_2$ and $\varepsilon > 1$.

**Normalized variables.** $c = \tilde c/M_1^{1/\alpha_1}$ and $\chi = K/(LM_1^{1/\alpha_1})$. With

$$\eta(\kappa) = \gamma^{\varepsilon/(\varepsilon-1)}\Bigl[1 + \frac{1 - \alpha_1}{1 - \alpha_2}\cdot\frac{1 - \kappa}{\kappa}\Bigr]^{\varepsilon/(\varepsilon-1)},$$

the source's characterization is the system

$$\frac{\dot c}{c} = \frac1\theta\bigl[(1 - \alpha_1)\gamma\eta^{1/\varepsilon}\lambda^{\alpha_1}\kappa^{-\alpha_1}\chi^{-\alpha_1} - \delta - \rho\bigr] - \frac{m_1}{\alpha_1},$$

$$\frac{\dot\chi}{\chi} = \lambda^{\alpha_1}\kappa^{1-\alpha_1}\chi^{-\alpha_1}\eta - \frac c\chi - \delta - n - \frac{m_1}{\alpha_1},$$

$$\frac{\dot\kappa}{\kappa} = \frac{(1 - \kappa)\bigl[\Delta\,\dot\chi/\chi + m_2 - (\alpha_2/\alpha_1)m_1\bigr]}{(1 - \varepsilon)^{-1} + \Delta(\kappa - \lambda)},$$

with $\lambda$ the function of $\kappa$ from [factor prices and the capital share](factor-prices-and-the-capital-share-in-the-static-equilibrium.md), initial conditions $\chi(0)$
and $\kappa(0)$, and the transversality condition

$$\lim_{t\to\infty}\exp\Bigl\{-\Bigl[\rho - \frac{(1 - \theta)m_1}{\alpha_1} - n\Bigr]t\Bigr\}\chi(t) = 0 .$$

The source's Proposition 3 states that under Assumptions 1 and 2 a competitive equilibrium satisfies this system and that any allocation satisfying it is a
competitive equilibrium. Its proof (Appendix A) applies the maximum principle and Arrow's sufficiency theorem to the planner's problem and the
welfare theorems to the decentralization. That characterization is taken from the source as given; it is not proved here.

## Depends on

- [Two-sector economy with different capital intensities](two-sector-economy-with-different-capital-intensities.md)
- [Factor prices and the capital share in the static equilibrium](factor-prices-and-the-capital-share-in-the-static-equilibrium.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.A, Assumption 1 (printed p.472); Section II.D, problem (SP′), equations (25)–(29), Assumption 2 and Proposition 3 (printed pp.478–480); Appendix A (printed p.493).
