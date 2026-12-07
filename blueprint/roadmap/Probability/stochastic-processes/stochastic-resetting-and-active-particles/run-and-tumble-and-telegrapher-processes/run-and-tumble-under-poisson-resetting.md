# Mean first-passage time of a run-and-tumble particle under Poisson resetting

Subjecting a 1D run-and-tumble searcher to Poisson resetting with velocity randomization yields a closed-form finite mean first-passage time that generalizes the Brownian resetting formula and recovers it in the diffusive limit.

Let $(X_t, \sigma_t)_{t \ge 0}$ be a 1D run-and-tumble particle with speed $v > 0$, tumble rate $\gamma > 0$, absorbing target at $0$, and initial position $x_0 > 0$ with symmetric initial velocity $\mathbb{P}(\sigma_0 = \pm 1) = \frac{1}{2}$. Suppose that at the arrivals of an independent Poisson process of rate $r > 0$, the particle resets simultaneously in position to $x_0$ and in velocity to a fresh symmetric draw $\pm v$. Write $\mu(r) = \sqrt{r(r + 2\gamma)}$.

The unreset survival Laplace transform for symmetric initial velocity is

$$
\tilde{q}_{\mathrm{sym}}(x_0, r) = \frac{\tilde{q}_+(x_0, r) + \tilde{q}_-(x_0, r)}{2} = \frac{1}{r}\left[1 - \frac{r + 2\gamma - \mu(r)}{2\gamma}\,e^{-\mu(r) x_0 / v}\right],
$$

with $r + 2\gamma - \mu(r) > 0$ for every $r, \gamma > 0$. Substituting into the universal Poisson resetting formula yields the exact finite mean first-passage time

$$
\mathrm{MFPT}_{\mathrm{RTP}}(r) = \frac{1}{r}\left[\frac{2\gamma}{r + 2\gamma - \sqrt{r(r + 2\gamma)}}\,\exp\!\left(\frac{\sqrt{r(r + 2\gamma)}\,x_0}{v}\right) - 1\right] \qquad (r > 0).
$$

For fixed $x_0 > 0$, $v > 0$, and $\gamma > 0$, $\mathrm{MFPT}_{\mathrm{RTP}}(r) \to +\infty$ as $r \to 0^+$ and as $r \to +\infty$, guaranteeing a finite optimal resetting rate $r^* > 0$. In the diffusive limit $v, \gamma \to \infty$ with $D = v^2 / (2\gamma)$ fixed, $\mathrm{MFPT}_{\mathrm{RTP}}(r) \to (e^{\sqrt{r / D}\,x_0} - 1) / r$, recovering the Brownian resetting formula.

## Depends on

- [Exact survival probability of a one-dimensional run-and-tumble particle on the half-line](run-and-tumble-half-line-survival-probability.md)
- [Universal mean first-passage time under Poisson resetting](../poisson-resetting-and-renewal-theory/general-mfpt-under-poisson-resetting.md)

## Proof depends on

- [Exact survival probability of a one-dimensional run-and-tumble particle on the half-line](run-and-tumble-half-line-survival-probability.md)
- [Universal mean first-passage time under Poisson resetting](../poisson-resetting-and-renewal-theory/general-mfpt-under-poisson-resetting.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Run and tumble particle under resetting: a renewal approach*, J. Phys. A: Math. Theor. 51 (2018), 475003, Section 3, [IOP](https://doi.org/10.1088/1751-8121/aae74e).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 6.2, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
