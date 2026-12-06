# Thermodynamic limit and polylogarithm equations of state for the ideal Bose gas

In the infinite-volume limit $L \to \infty$ at $\mu < 0$, the pressure and particle density of the $d$-dimensional ideal Bose gas are given explicitly by the polylogarithms $g_{d/2+1}(z)$ and $g_{d/2}(z)$ at fugacity $z = e^{\beta\mu} \in (0, 1)$.

Let $d \ge 1$, $m > 0$, $\hbar > 0$, $g \ge 1$, $\beta > 0$, and $\mu < 0$, with fugacity $z = e^{\beta \mu} \in (0, 1)$. Define the thermal de Broglie wavelength and the Bose–Einstein polylogarithm function for $\alpha > 0$ and $z \in [0, 1)$ by

$$
\lambda_\beta = \sqrt{\frac{2\pi \hbar^2 \beta}{m}},
\qquad
g_\alpha(z) = \sum_{n=1}^{\infty} \frac{z^n}{n^\alpha}.
$$

**Theorem.** As $L \to \infty$, the finite-volume ideal Bose gas pressure $p_L^{\mathrm{B}}(\beta, \mu)$ and mean density $\rho_L^{\mathrm{B}}(\beta, \mu)$ converge to

$$
\beta p^{\mathrm{B}}(\beta, \mu) = \frac{g}{\lambda_\beta^d}\, g_{d/2 + 1}(e^{\beta \mu}),
\qquad
\rho^{\mathrm{B}}(\beta, \mu) = \frac{g}{\lambda_\beta^d}\, g_{d/2}(e^{\beta \mu}).
$$

For fixed $\beta > 0$, the map $\mu \mapsto \rho^{\mathrm{B}}(\beta, \mu)$ is strictly increasing and real-analytic on $(-\infty, 0)$, tends to $0$ as $\mu \to -\infty$, and has supremum

$$
\rho_c(d, \beta) := \lim_{\mu \uparrow 0} \rho^{\mathrm{B}}(\beta, \mu) = \frac{g}{\lambda_\beta^d} \sum_{n=1}^{\infty} \frac{1}{n^{d/2}} = \begin{cases} +\infty & \text{if } d \in \{1, 2\}, \\ \dfrac{g}{\lambda_\beta^d}\, \zeta(d/2) < \infty & \text{if } d \ge 3, \end{cases}
$$

where $\zeta(s) = \sum_{n=1}^{\infty} n^{-s}$ is the Riemann zeta function.

## Depends on

- [Grand potential of ideal Bose and Fermi gases in a box](ideal-quantum-gas-grand-potential.md): finite-volume ideal Bose gas grand potential and pressure $p_L^{\mathrm{B}}$

## Proof depends on

- [Grand potential of ideal Bose and Fermi gases in a box](ideal-quantum-gas-grand-potential.md): Riemann-sum convergence of $L^{-d} \sum_k$ to $(2\pi)^{-d} \int_{\mathbb{R}^d} dk$, term-by-term expansion of $-\log(1 - z e^{-\beta\varepsilon_k})$, and Gaussian integration

## Sources

- K. Huang, *Statistical Mechanics*, 2nd ed., Wiley, 1987, Chapter 12, §12.3, Eqs. (12.40)–(12.48), [ISBN 978-0-471-81518-1](https://www.wiley.com/en-us/Statistical+Mechanics%2C+2nd+Edition-p-9780471815181).
- R. K. Pathria and P. D. Beale, *Statistical Mechanics*, 3rd ed., Academic Press, 2011, Chapter 7, §7.1, and §13.6 (The ideal Bose gas in arbitrary dimensions) for $d \ne 3$, [doi:10.1016/C2009-0-62310-2](https://doi.org/10.1016/C2009-0-62310-2).
