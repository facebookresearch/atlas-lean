# Delayed-effector model identifiability from V, E

This page asks which parameters of an eclipse-phase model of acute infection with a delayed effector CD8$^+$ T cell response can, in principle, be recovered from noise-free, unlimited observations of both the viral load and the effector cells.

**Model 4 (delayed effector response).** Target cells $T$ are infected by virus $V$ at rate $\beta$ and enter an eclipse phase $I_1$ (infected, not producing virus). They become productively infected cells $I_2$ at rate $k$, which produce virus at rate $\pi$, and virus is cleared at rate $c$. Effector CD8$^+$ T cells $E$ are recruited in proportion to $I_2$ at rate $\lambda/(K_E + E)$, where $\lambda$ is the maximum influx and $K_E$ the effector level at which the influx is half-maximal. They proliferate at rate $\eta E I_2(t-\tau_I)$ after interacting with cells that became productively infected $\tau_I$ days earlier, and die at rate $d_E$. Productively infected cells die at nonspecific rate $\delta$ and are killed by effectors at rate $\delta_E E I_2/(K_\delta + I_2)$, where $\delta_E$ is the maximum per capita killing rate and $K_\delta$ the $I_2$ level at which killing is half-maximal. All parameters are positive and unknown:

$$\dot T = -\beta T V,\qquad \dot I_1 = \beta TV - kI_1,\qquad \dot I_2 = kI_1 - \delta I_2 - \frac{\delta_E E I_2}{K_\delta + I_2},$$

$$\dot V = \pi I_2 - cV,\qquad \dot E = \frac{\lambda I_2}{K_E + E} + \eta E I_2(t - \tau_I) - d_E E,$$

with the delay replaced by a linear chain of three compartments with rates $3/\tau_I$, so that Model 4 is a system of ordinary differential equations.

A model $\dot x = f(x,p)$, $y = g(x,p)$, with states $x$, parameter vector $p$ and observed output $y$, is **globally structurally identifiable** if $g(x,p) = g(x,\hat p)$ for all $t$ implies $p = \hat p$. Here the output is the pair $y = (V, E)$.

**Proposition (Model 4).** Model 4 from $V$ and $E$: $\beta, k, c, d_E, \delta, K_E, \tau_I$ are globally identifiable, together with $\lambda/\eta$, $\pi/\eta$, $\delta_E\eta$ and $K_\delta\eta$; fixing $\eta$ restores full identifiability.

## Sources

- Y. R. Liyanage, N. Heitzman-Breen, N. Tuncer and S. M. Ciupe, "Identifiability investigation of within-host models of acute virus infection", Mathematical Biosciences and Engineering 21 (2024), Eqs. (2.1)–(2.7), Definitions 1–3, Proposition 4, <https://doi.org/10.3934/mbe.2024325>, PMCID: PMC12182237.
