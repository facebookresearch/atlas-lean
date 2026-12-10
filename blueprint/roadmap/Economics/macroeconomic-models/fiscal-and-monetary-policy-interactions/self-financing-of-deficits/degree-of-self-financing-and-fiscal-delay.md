# Self-financing rises to one as fiscal adjustment is delayed

In the [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md),
suppose $\omega < 1$ and $\tau_y > 0$, and let fiscal policy follow the baseline rule with adjustment speed $\tau_d \in (0, 1)$.
Define the degree of self-financing of a date-0 deficit shock $\varepsilon_0 \ne 0$ by

$$\nu = \frac{\tau_y\sum_{k\ge0}\beta^k\mathbb{E}_0[y_k] + \frac{D_{ss}}{Y_{ss}}\pi_0}{\varepsilon_0},\qquad
\nu_y = \frac{\tau_y\sum_{k\ge0}\beta^k\mathbb{E}_0[y_k]}{\varepsilon_0},\qquad \nu_p = \frac{D_{ss}\pi_0}{Y_{ss}\varepsilon_0},$$

in the [unique bounded equilibrium](unique-bounded-equilibrium-with-deficit-shocks.md); by linearity these ratios do not depend on $\varepsilon_0$. Then:

1. $\nu$ is decreasing in $\tau_d$;
2. $\nu \to 1$ as $\tau_d \to 0$ from above; the limiting path is the unique bounded equilibrium at $\tau_d = 0$, and along
   it expected real debt returns to steady state, $\lim_{k\to\infty}\mathbb{E}_t[d_{t+k}] = 0$;

3. the slope $\kappa$ of the Phillips curve does not affect these monotonicity and limit properties, and
   $\nu_y = \frac{\tau_y}{\kappa D_{ss}/Y_{ss} + \tau_y}\nu$, $\nu_p = \frac{\kappa D_{ss}/Y_{ss}}{\kappa D_{ss}/Y_{ss} + \tau_y}\nu$; with rigid prices
   ($\kappa = 0$) all self-financing is through the tax base.

## Depends on

- [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md)
- [Unique bounded equilibrium with deficit shocks](unique-bounded-equilibrium-with-deficit-shocks.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 4: Definition 2 with equations (22)–(23), Theorem 1 with footnote 17, and Proposition 2 with equation (24).
