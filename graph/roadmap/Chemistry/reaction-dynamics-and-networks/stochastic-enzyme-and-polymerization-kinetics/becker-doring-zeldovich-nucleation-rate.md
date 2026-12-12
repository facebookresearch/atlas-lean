# Becker–Döring–Zeldovich Steady-State Nucleation Rate

The steady flux of clusters through a nucleation barrier in the Becker–Döring attachment–detachment model has an exact series formula, and in the high-barrier limit it equals the Zeldovich factor times the attachment frequency at the critical size times the Boltzmann-weighted critical cluster population.

Model. Clusters of $n \ge 1$ molecules gain one molecule at rate $\beta_n > 0$ per cluster and lose one at rate $\alpha_{n+1} > 0$ from size $n+1$. Fix a monomer population $N_1 > 0$ and a free-energy function $\Delta G$ of cluster size, and define the constrained equilibrium distribution $N_1^{\mathrm{eq}} = N_1$ and $N_n^{\mathrm{eq}} = N_1 e^{-\Delta G(n)/k_B T}$ for $n \ge 2$, with detachment rates fixed by detailed balance, $\alpha_{n+1} N_{n+1}^{\mathrm{eq}} = \beta_n N_n^{\mathrm{eq}}$. A steady state with Szilard boundary conditions is a sequence $(f_n)_{1 \le n \le M}$ with $f_1 = N_1$, $f_M = 0$ for a sink size $M \ge 3$, and constant net flux $J = \beta_n f_n - \alpha_{n+1} f_{n+1}$ for $1 \le n \le M-1$.

Theorem (exact flux). The steady state exists, is unique, and its flux is

$$
J = \Bigl(\sum_{n=1}^{M-1} \frac{1}{\beta_n N_n^{\mathrm{eq}}}\Bigr)^{-1} .
$$

Theorem (Zeldovich asymptotics, capillarity model). Let $k_B T > 0$, $a > 0$, $\Delta\mu > 0$, $\Delta G(n) = -n\Delta\mu + a n^{2/3}$, and $\beta_n = b\, n^{\gamma}$ with $b > 0$ and $\gamma \ge 0$. The continuous function $\Delta G$ on $(0,\infty)$ has a unique maximum at $n^* = 8a^3/(27\Delta\mu^3)$ with

$$
\Delta G^* = \Delta G(n^*) = \frac{4a^3}{27\,\Delta\mu^2}, \qquad Z = \sqrt{\frac{\lvert \Delta G''(n^*) \rvert}{2\pi k_B T}} = \frac{3\,\Delta\mu^2}{4\sqrt{\pi a^3 k_B T}} .
$$

If $\Delta\mu/k_BT \to 0^{+}$ with $a/k_BT$, $b$, $\gamma$ fixed, and the sink size satisfies $2n^* \le M \le (k_BT/\Delta\mu)^{K}$ for a fixed $K > 3$, then

$$
J \sim Z\, \beta(n^*)\, N_1\, e^{-\Delta G^*/k_B T}, \qquad \beta(n^*) = b\,(n^*)^{\gamma},
$$

meaning that the ratio of the two sides tends to $1$.

## Context

This is the central formula of classical nucleation theory for condensation, crystallization and precipitation, connecting the thermodynamic barrier and its curvature to a measurable nucleation rate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $J = \beta_n N_n^{\mathrm{eq}}\,(f_n/N_n^{\mathrm{eq}} - f_{n+1}/N_{n+1}^{\mathrm{eq}})$ by detailed balance and summing the telescoping identities from $n = 1$ to $M-1$ with the boundary values gives the exact flux, and back-substitution gives the unique profile. For the asymptotics, the sum $\sum_n e^{\Delta G(n)/k_BT}/(b n^{\gamma})$ is dominated by a window of width of order $(k_BT/\lvert\Delta G''(n^*)\rvert)^{1/2}$, which is of order $(k_BT/\Delta\mu)^2$ and therefore large but small compared with $n^*$, of order $(k_BT/\Delta\mu)^3$; Laplace's method for sums (Euler–Maclaurin comparison with the Gaussian integral) gives $\sqrt{2\pi k_BT/\lvert\Delta G''(n^*)\rvert}\, e^{\Delta G^*/k_BT}/\beta(n^*)$, while terms outside the window, including the $n = 1$ term and the polynomially many terms up to $M$, are exponentially smaller. Prerequisites are telescoping sums, Laplace's method with explicit error control for sums of log-concave-near-the-peak summands, and calculus for the capillarity free energy.

## Sources

- R. Becker and W. Döring, Kinetische Behandlung der Keimbildung in übersättigten Dämpfen, Ann. Phys. 416 (1935) 719–752. [doi:10.1002/andp.19354160806](https://doi.org/10.1002/andp.19354160806)
