# Zero-temperature Fermi sea and degeneracy pressure of the ideal Fermi gas

As $T \downarrow 0$ at fixed density $\rho > 0$, the three-dimensional ideal spin-degenerate Fermi gas fills the momentum ball $\|k\|_2 \le k_F$, giving exact Fermi energy $\varepsilon_F$, ground energy density $\frac{3}{5}\rho\varepsilon_F$, and positive degeneracy pressure.

Let mass $m > 0$, $\hbar > 0$, spin degeneracy $g \ge 1$, and fix density $\rho > 0$, and let $\varepsilon_k = \hbar^2 \|k\|_2^2 / (2m)$ for $k \in \mathbb{R}^3$. In the thermodynamic limit $L \to \infty$, the density, energy density and pressure of the ideal Fermi gas at inverse temperature $\beta > 0$ and chemical potential $\mu \in \mathbb{R}$ are

$$
\rho^{\mathrm{F}}(\beta, \mu) = \frac{g}{(2\pi)^3} \int_{\mathbb{R}^3} \frac{dk}{e^{\beta(\varepsilon_k - \mu)} + 1},
\qquad
u^{\mathrm{F}}(\beta, \mu) = \frac{g}{(2\pi)^3} \int_{\mathbb{R}^3} \frac{\varepsilon_k\, dk}{e^{\beta(\varepsilon_k - \mu)} + 1},
\qquad
p^{\mathrm{F}}(\beta, \mu) = \frac{g}{(2\pi)^3 \beta} \int_{\mathbb{R}^3} \log\big(1 + e^{-\beta(\varepsilon_k - \mu)}\big)\, dk.
$$

Define the *Fermi wavenumber* $k_F > 0$ and *Fermi energy* $\varepsilon_F > 0$ by

$$
k_F = \Big(\frac{6\pi^2 \rho}{g}\Big)^{1/3},
\qquad
\varepsilon_F = \frac{\hbar^2 k_F^2}{2m}.
$$

**Theorem.** For each $\beta > 0$, let $\mu(\beta, \rho)$ be the unique solution of $\rho^{\mathrm{F}}(\beta, \mu) = \rho$. As $\beta \to +\infty$ (temperature $T \downarrow 0$):

1. $\mu(\beta, \rho) \to \varepsilon_F$, and the momentum occupation density $(e^{\beta(\varepsilon_k - \mu)} + 1)^{-1}$ converges pointwise on $\{\|k\|_2 \neq k_F\}$ and in $L^1(\mathbb{R}^3)$ to the indicator $\mathbf{1}_{\{\|k\|_2 \le k_F\}}$ (the Fermi sea).

2. The ground-state energy density and degeneracy pressure satisfy

$$
u_0 = \lim_{\beta \to \infty} u^{\mathrm{F}}(\beta, \mu(\beta,\rho)) = \frac{3}{5}\, \rho\, \varepsilon_F,
\qquad
P_0 = \lim_{\beta \to \infty} p^{\mathrm{F}}(\beta, \mu(\beta,\rho)) = \frac{2}{5}\, \rho\, \varepsilon_F > 0.
$$

For spin-$1/2$ electrons ($g = 2$), $k_F = (3\pi^2 \rho)^{1/3}$ and $P_0 = \frac{2}{5}\rho\varepsilon_F \propto \rho^{5/3}$.

## Depends on

- [Grand potential of ideal Bose and Fermi gases in a box](ideal-quantum-gas-grand-potential.md): ideal Fermi gas finite-volume grand potential and pressure
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): pointwise $\beta \to \infty$ step-function limit of the Fermi–Dirac occupation function

## Proof depends on

- [Grand potential of ideal Bose and Fermi gases in a box](ideal-quantum-gas-grand-potential.md): thermodynamic-limit integral expressions for $\rho^{\mathrm{F}}, u^{\mathrm{F}}, p^{\mathrm{F}}$
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): convergence of $f(\varepsilon)$ to $\mathbf{1}_{\{\varepsilon < \mu\}}$

## Sources

- K. Huang, *Statistical Mechanics*, 2nd ed., Wiley, 1987, Chapter 11, §11.1, [ISBN 978-0-471-81518-1](https://www.wiley.com/en-us/Statistical+Mechanics%2C+2nd+Edition-p-9780471815181).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics*, Saunders College, 1976, Chapter 2, Eqs. (2.21)–(2.37), [ISBN 978-0-03-083993-1](https://www.cengage.com/c/solid-state-physics-1e-ashcroft-mermin/9780030839931/).
