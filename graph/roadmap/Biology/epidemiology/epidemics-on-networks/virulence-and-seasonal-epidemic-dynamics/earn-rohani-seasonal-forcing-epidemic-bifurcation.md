# Earn–Rohani–Bolker–Grenfell seasonal forcing epidemic bifurcation theorem

This node covers the dynamical scaling and bifurcation theorem of D. J. D. Earn, P. Rohani, B. M. Bolker, and B. T. Grenfell (2000) for seasonally forced SEIR/SIR childhood epidemics (such as measles). Consider the seasonally forced SEIR ODE with per-capita birth rate $\nu > 0$, vaccination fraction $p \in [0, 1)$, and $1$-year periodic transmission rate $\beta(t) = \beta_0\,(1 + \alpha \cos(2\pi t))$ (or school-term forcing). Earn et al. proved an exact scaling invariance: changing the birth rate $\nu \mapsto \nu'$ or vaccination coverage $p \mapsto p'$ at fixed $R_0 = \beta_0 / \gamma$ is dynamically equivalent—up to an explicit rescaling of compartment densities—to replacing the baseline transmission rate by the effective parameter $\beta_{\mathrm{eff}} = \beta_0\,(1 - p)\,\nu' / \nu$. Consequently, the complete bifurcation diagram of periodic and chaotic epidemic attractors (annual cycles, period-doubling cascades to biennial and multi-annual cycles, coexisting attractors, and chaotic bands) as birth rates and vaccination evolve is governed by a single one-dimensional slice in effective contact rate $\beta_{\mathrm{eff}}$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the seasonally forced SEIR/SIR system with birth rate $\nu$, vaccination fraction $p$, and periodic contact rate $\beta(t)$.
2. Exact algebraic derivation of the Earn–Rohani–Bolker–Grenfell parameter-scaling invariance mapping $(\nu, p, \beta_0)$ onto effective baseline transmission $\beta_{\mathrm{eff}} = \beta_0 (1 - p) \nu' / \nu$ in the fast-epidemic / endemic scaling regime.
3. Poincaré stroboscopic-map analysis of the forced SIR/SEIR oscillator establishing the primary period-doubling bifurcation from annual ($1$-year) to biennial ($2$-year) epidemic cycles as forcing amplitude $\alpha$ or $\beta_{\mathrm{eff}}$ crosses threshold.

## Sources

- D. J. D. Earn, P. Rohani, B. M. Bolker, and B. T. Grenfell, "A simple model for complex dynamical transitions in epidemics", *Science* 287 (2000), 667–670.
- I. B. Schwartz and H. L. Smith, "Infinite subharmonic bifurcation in an SEIR epidemic model", *Journal of Mathematical Biology* 18 (1983), 233–253.
