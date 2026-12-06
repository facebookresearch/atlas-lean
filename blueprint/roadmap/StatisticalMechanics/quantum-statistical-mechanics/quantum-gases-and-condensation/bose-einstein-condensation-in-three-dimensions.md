# Finite-size scaling, condensed pressure, and dimensional threshold of ideal BEC

Extending the spinless 3D condensation theorem to spin degeneracy $g \ge 1$, the condensed phase ($\rho > g\zeta(3/2)\lambda_\beta^{-3}$) exhibits finite-size scaling $-\beta\mu_L \sim g/(L^3(\rho-\rho_c))$ and constant pressure $g\zeta(5/2)/(\beta\lambda_\beta^3)$, while $d \in \{1, 2\}$ never condenses.

Let $d \ge 1$, $m > 0$, $\hbar > 0$, spin degeneracy $g \ge 1$, $\beta > 0$, and fix total particle density $\rho > 0$. For each periodic cube $[0, L]^d$ ($L > 0$), let $\mu_L(\rho) < 0$ be the unique solution of $\rho_L^{\mathrm{B}}(\beta, \mu_L) = \rho$, with ground-mode density $\rho_{0,L} = g L^{-d} (e^{-\beta\mu_L} - 1)^{-1}$. In $d = 3$, set $\rho_c(\beta) = g\,\zeta(3/2)\,\lambda_\beta^{-3}$ (scaling the spinless threshold by $g$) and critical temperature (in units $k_B = 1$)

$$
T_c(\rho) = \frac{2\pi \hbar^2}{m} \Big(\frac{\rho}{g\,\zeta(3/2)}\Big)^{2/3}.
$$

**Theorem (Einstein, 1925; Bratteli–Robinson).** Extending the spinless 3D condensation law (the law for $g$-fold degeneracy is the spinless law at density $\rho / g$):

1. (Finite-size chemical-potential scaling and condensate fraction in $d = 3$.) For $\rho > \rho_c(\beta)$ ($0 < T < T_c(\rho)$), as $L \to \infty$ the chemical potential vanishes as

$$
-\beta \mu_L(\rho) = \frac{g}{L^3\big(\rho - \rho_c(\beta)\big)} + o(L^{-3}),
$$

while the macroscopic condensate fraction, which is the [condensation theorem for the ideal Bose gas](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/condensation-of-the-ideal-bose-gas.md) at density $\rho / g$, satisfies

$$
\lim_{L \to \infty} \frac{\rho_{0,L}}{\rho} = 1 - \frac{\rho_c(\beta)}{\rho} = 1 - \Big(\frac{T}{T_c(\rho)}\Big)^{3/2} > 0.
$$

2. (Condensed-phase equation of state.) For every $\rho \ge \rho_c(\beta)$ in $d = 3$, the limiting grand-canonical pressure is independent of $\rho$ (infinite isothermal compressibility) and equals

$$
\lim_{L \to \infty} p_L^{\mathrm{B}}(\beta, \mu_L(\rho)) = \frac{g\,\zeta(5/2)}{\beta\,\lambda_\beta^3}.
$$

3. (Absence of condensation in $d \in \{1, 2\}$.) Because $g_{d/2}(z) \to +\infty$ as $z \uparrow 1$ for $d \in \{1, 2\}$, for every $\rho > 0$ and $\beta > 0$ there is a unique $\mu^* < 0$ solving $g\,\lambda_\beta^{-d} g_{d/2}(e^{\beta\mu^*}) = \rho$, so $\mu_L(\rho) \to \mu^* < 0$ and $\lim_{L \to \infty} \rho_{0,L} = 0$.

## Depends on

- [Condensation of the ideal Bose gas](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/condensation-of-the-ideal-bose-gas.md): spinless 3D ideal Bose gas condensation theorem at $g = 1$
- [Thermodynamic limit and polylogarithm equations of state for the ideal Bose gas](bose-einstein-polylogarithm-state-equations.md): infinite-volume $d$-dimensional polylogarithm equations of state and $g_{d/2}(1)$
- [Grand potential of ideal Bose and Fermi gases in a box](ideal-quantum-gas-grand-potential.md): finite-volume ideal Bose gas mode sum with degeneracy $g$

## Proof depends on

- [Condensation of the ideal Bose gas](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/condensation-of-the-ideal-bose-gas.md): reduction of $g$-fold degenerate 3D mode sums to $g = 1$ at rescaled density $\rho / g$
- [Thermodynamic limit and polylogarithm equations of state for the ideal Bose gas](bose-einstein-polylogarithm-state-equations.md): divergence of $g_{d/2}(z)$ as $z \uparrow 1$ for $d \in \{1, 2\}$ and limit $g_{5/2}(1) = \zeta(5/2)$

## Sources

- A. Einstein, "Quantentheorie des einatomigen idealen Gases. Zweite Abhandlung", *Sitzungsberichte der Preussischen Akademie der Wissenschaften* (1925), 3–14; reprinted in *Albert Einstein: Akademie-Vorträge*, Wiley-VCH, 2005, pp. 245–257, [doi:10.1002/3527608958.ch28](https://doi.org/10.1002/3527608958.ch28).
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.2.5, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
- K. Huang, *Statistical Mechanics*, 2nd ed., Wiley, 1987, Chapter 12, §12.3, [ISBN 978-0-471-81518-1](https://www.wiley.com/en-us/Statistical+Mechanics%2C+2nd+Edition-p-9780471815181).
