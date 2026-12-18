# Earn–Rohani–Bolker–Grenfell seasonal forcing epidemic transitions

This node covers the recruitment-scaling equivalence, and the numerically computed bifurcation structure, of D. J. D. Earn, P. Rohani, B. M. Bolker, and B. T. Grenfell (2000) for seasonally forced SEIR/SIR childhood epidemics (such as measles). Consider the seasonally forced SEIR ODE with birth rate $\nu > 0$, which enters only the inflow to the susceptible class, host mortality $\mu > 0$, vaccinated fraction $p \in [0, 1)$ of newborns, and $1$-year periodic transmission rate $\beta(t) = \beta_0\,(1 + \alpha \cos(2\pi t))$ (or school-term forcing). Earn et al. derived, by an explicit affine rescaling of the compartments, that the birth rate and the vaccination level enter the dynamics only through the product $\beta_0 \nu (1 - p)$: vaccinating a fraction $p$ is exactly equivalent to replacing $\beta_0$ by $\beta_0 (1 - p)$, and changing the birth rate from $\nu$ to $\nu'$ is exactly equivalent to replacing $\beta_0$ by $\beta_0 \nu'/\nu$. Both therefore act through the effective transmission rate $\beta_{\mathrm{eff}} = \beta_0\,(1 - p)\,\nu' / \nu$, so the bifurcation diagram is a one-parameter diagram in $\beta_{\mathrm{eff}}$. Its structure is shown numerically, not proved: for term-time forcing they computed a unique annual attractor at high $\beta_{\mathrm{eff}}$ and, as $\beta_{\mathrm{eff}}$ decreases, biennial and 3- to 8-year cycles with coexisting attractors whose basins are intermixed; at higher seasonal amplitude this region also contains chaotic attractors.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the seasonally forced SEIR/SIR system with birth rate $\nu$, host mortality $\mu$, vaccination fraction $p$, and periodic contact rate $\beta(t)$.
2. Derivation of the Earn–Rohani–Bolker–Grenfell recruitment scaling: the affine change of variables $(S, E, I, R) = (1 - p)(S', E', I', R') + (0, 0, 0, \nu p/\mu)$ that removes vaccination at the cost of $\beta_0 \mapsto \beta_0 (1 - p)$, and the linear rescaling by $\nu'/\nu$ that turns a change of birth rate $\nu \mapsto \nu'$ into $\beta_0 \mapsto \beta_0 \nu'/\nu$, giving $\beta_{\mathrm{eff}} = \beta_0 (1 - p) \nu' / \nu$.
3. Numerical bifurcation analysis of the stroboscopic (annual) map of the forced SIR/SEIR oscillator in $\beta_{\mathrm{eff}}$, showing the transition from annual ($1$-year) to biennial ($2$-year) and multiennial epidemic cycles and the coexisting attractors computed by Earn et al.

## Sources

- D. J. D. Earn, P. Rohani, B. M. Bolker, and B. T. Grenfell, "A simple model for complex dynamical transitions in epidemics", *Science* 287 (2000), 667–670, note 9 (recruitment scaling) and Fig. 1 (numerical bifurcation diagram).
- I. B. Schwartz and H. L. Smith, "Infinite subharmonic bifurcation in an SEIR epidemic model", *Journal of Mathematical Biology* 18 (1983), 233–253.
